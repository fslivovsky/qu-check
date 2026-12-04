/-
# QlrupChecker.Derive — resolution and universal reduction on literal sets (proved)

The two operations a derivation step is made of, on clauses represented as hash sets of
literals, with their soundness:

* `resolveStep R A` resolves `R` with the clause `A` if exactly one literal of `A` clashes with
  `R`; the result follows from `R` and `A` (`resolveStep_sat`).
* `reduceSet c R` removes the universal literals that no existential variable or gate of `R`
  depends on (`QlrupChecker.Reduce`). Clauses are read with the gates at their values: if `R`
  follows from a function `f` of the variables such that the formula with matrix `f` is true,
  then `f` can be strengthened to such a function from which the reduced clause follows
  (`reduceSet_sound`).
-/
import QlrupChecker.Reduce
import Std.Data.HashSet

namespace Qlrup

open Qbf Qcir

abbrev LitSet := Std.HashSet Lit

theorem negLit_negLit (l : Lit) : negLit (negLit l) = l := by
  obtain ⟨v, b⟩ := l; simp [negLit]

theorem negLit_ne (l : Lit) : negLit l ≠ l := by
  obtain ⟨v, b⟩ := l; cases b <;> simp [negLit]

/-- Some literal of `R` is true under `τ`. -/
def SatBy (τ : Assignment) (R : LitSet) : Prop := ∃ l, l ∈ R ∧ τ l.1 = l.2

/-- `R` does not contain complementary literals. -/
def NoTaut (R : LitSet) : Prop := ∀ l, l ∈ R → negLit l ∉ R

theorem not_taut_of_noTautL {A : List Lit} (h : NoTautL A) : ¬ Taut A := by
  rw [taut_iff]
  rintro ⟨l, hl, hl'⟩
  exact h l hl hl'

theorem satBy_ofList {τ : Assignment} {A : List Lit} :
    SatBy τ (Std.HashSet.ofList A) ↔ CNF.Clause.eval τ A = true := by
  rw [clause_eval_iff]
  constructor
  · rintro ⟨l, hl, hτ⟩
    exact ⟨l, by simpa using hl, hτ⟩
  · rintro ⟨l, hl, hτ⟩
    exact ⟨l, by simpa using hl, hτ⟩

theorem satBy_toList {τ : Assignment} {R : LitSet} :
    CNF.Clause.eval τ R.toList = true ↔ SatBy τ R := by
  rw [clause_eval_iff]
  constructor
  · rintro ⟨l, hl, hτ⟩
    exact ⟨l, by simpa using hl, hτ⟩
  · rintro ⟨l, hl, hτ⟩
    exact ⟨l, by simpa using hl, hτ⟩

/-! ## Resolution -/

/-- Resolves `R` with `A` on the unique literal of `A` whose negation is in `R`. Without such a
literal, `R` stays the same; with several, the step fails. -/
def resolveStep (R : LitSet) (A : List Lit) : Option LitSet :=
  match A.filter (fun l => R.contains (negLit l)) with
  | [] => some R
  | [p] => some ((R.erase (negLit p)).insertMany (A.filter (fun l => l != p)))
  | _ => none

theorem mem_resolvent {R : LitSet} {A : List Lit} {p l : Lit} :
    l ∈ (R.erase (negLit p)).insertMany (A.filter (fun l => l != p)) ↔
      (l ∈ R ∧ l ≠ negLit p) ∨ (l ∈ A ∧ l ≠ p) := by
  rw [Std.HashSet.mem_insertMany_list, Std.HashSet.mem_erase]
  simp only [List.contains_eq_mem, List.mem_filter, bne_iff_ne, ne_eq, decide_eq_true_eq,
    beq_eq_false_iff_ne]
  constructor
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨h2, fun h => h1 h.symm⟩
    · exact Or.inr h
  · rintro (⟨h1, h2⟩ | h)
    · exact Or.inl ⟨fun h => h2 h.symm, h1⟩
    · exact Or.inr h

theorem resolveStep_sat {R R' : LitSet} {A : List Lit} {τ : Assignment}
    (h : resolveStep R A = some R') (hR : SatBy τ R) (hA : CNF.Clause.eval τ A = true) :
    SatBy τ R' := by
  unfold resolveStep at h
  split at h
  · cases h; exact hR
  · cases h
    obtain ⟨l, hl, hlτ⟩ := hR
    obtain ⟨a, ha, haτ⟩ := clause_eval_iff.mp hA
    rename_i p _
    by_cases hap : a = p
    · -- The pivot is true, so its negation in `R` is false, and `l` is another literal.
      refine ⟨l, mem_resolvent.mpr (Or.inl ⟨hl, ?_⟩), hlτ⟩
      rintro rfl
      subst hap
      obtain ⟨v, b⟩ := a
      simp only [negLit] at hlτ
      simp only at haτ
      rw [haτ] at hlτ
      cases b <;> simp at hlτ
    · exact ⟨a, mem_resolvent.mpr (Or.inr ⟨ha, hap⟩), haτ⟩
  · cases h

theorem resolveStep_noTaut {R R' : LitSet} {A : List Lit}
    (h : resolveStep R A = some R') (hR : NoTaut R) (hA : NoTautL A) : NoTaut R' := by
  unfold resolveStep at h
  split at h
  · cases h; exact hR
  · rename_i p hf
    cases h
    -- Every literal of `A` that clashes with `R` is the pivot.
    have clash : ∀ x, x ∈ A → negLit x ∈ R → x = p := by
      intro x hx hxR
      have : x ∈ A.filter (fun l => R.contains (negLit l)) :=
        List.mem_filter.mpr ⟨hx, Std.HashSet.mem_iff_contains.mp hxR⟩
      rw [hf] at this
      simpa using this
    intro l hl hl'
    rcases mem_resolvent.mp hl with ⟨h1, _⟩ | ⟨h1, h2⟩
    · rcases mem_resolvent.mp hl' with ⟨h3, _⟩ | ⟨h3, h4⟩
      · exact hR l h1 h3
      · exact h4 (clash _ h3 (by rw [negLit_negLit]; exact h1))
    · rcases mem_resolvent.mp hl' with ⟨h3, _⟩ | ⟨h3, _⟩
      · exact h2 (clash _ h1 h3)
      · exact hA l h1 h3
  · cases h

/-! ## The formula, as used by reduction -/

/-- A formula together with the masks of its gates. -/
structure Ctx where
  q : Qcir
  cones : Cones
  deriving Inhabited

/-- The formula is well-formed and the masks pass the test. -/
def Ctx.Valid (c : Ctx) : Prop := c.q.wf = true ∧ conesOk c.q c.cones = true

/-! ## Universal reduction -/

/-- Removes the universal literals of `R` that no existential variable or gate of `R` depends
on. -/
def reduceSet (c : Ctx) (R : LitSet) : LitSet :=
  let L := R.toList
  let L' := reduceList c.q c.cones L
  if L'.length == L.length then R else Std.HashSet.ofList L'

theorem mem_reduceSet {c : Ctx} {R : LitSet} {l : Lit} (h : l ∈ reduceSet c R) : l ∈ R := by
  unfold reduceSet at h
  simp only at h
  split at h
  · exact h
  · have : l ∈ reduceList c.q c.cones R.toList := by simpa using h
    exact Std.HashSet.mem_toList.mp (List.mem_filter.mp this).1

theorem reduceSet_noTaut {c : Ctx} {R : LitSet} (h : NoTaut R) : NoTaut (reduceSet c R) :=
  fun l hl hl' => h l (mem_reduceSet hl) (mem_reduceSet hl')

theorem satBy_reduceSet {c : Ctx} {R : LitSet} {τ : Assignment}
    (h : CNF.Clause.eval τ (reduceList c.q c.cones R.toList) = true) :
    SatBy τ (reduceSet c R) := by
  obtain ⟨l, hl, hlτ⟩ := clause_eval_iff.mp h
  refine ⟨l, ?_, hlτ⟩
  unfold reduceSet
  simp only
  split
  · exact Std.HashSet.mem_toList.mp (List.mem_filter.mp hl).1
  · simpa using hl

/-- If `R` follows from a function `f` such that the formula with matrix `f` is true, then `f`
can be strengthened to such a function from which the reduced clause follows. -/
theorem reduceSet_sound {c : Ctx} (hc : c.Valid) {R : LitSet} (hnt : NoTaut R)
    {σ₀ : Assignment} {f : Assignment → Bool} (hf : evalPrefixF c.q.pre σ₀ f)
    (hR : ∀ σ, f σ = true → SatBy (c.q.extend σ) R) :
    ∃ f' : Assignment → Bool, evalPrefixF c.q.pre σ₀ f' ∧ (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → SatBy (c.q.extend σ) (reduceSet c R) := by
  have hntL : NoTautL R.toList := fun l hl hl' =>
    hnt l (Std.HashSet.mem_toList.mp hl) (Std.HashSet.mem_toList.mp hl')
  obtain ⟨f', hf', himp, hfin⟩ := reduceList_sound hc.1 hc.2 hntL hf
    (fun σ hσ => satBy_toList.mpr (hR σ hσ))
  exact ⟨f', hf', himp, fun σ hσ => satBy_reduceSet (hfin σ hσ)⟩

end Qlrup
