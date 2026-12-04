/-
# QlrupChecker.Reduce — universal reduction by dependencies (proved)

The semantic core of the checker. Clauses are over the variables and gates of a formula `q` and
are read under `q.extend σ`, the assignment `σ` of the variables extended by the values of the
gates. So a clause is a Boolean function of `σ`, and the facts the checker collects are of the
form "the formula `q.pre . f` is true", for a function `f` that implies the clauses derived so
far.

`evalPrefixF_reduce` is universal reduction for such functions: if `f` implies `ψ ∨ ℓ` for a
literal `ℓ` of a universal variable `u`, and `ψ` depends neither on `u` nor on an existential
variable quantified after `u`, then `f` can be strengthened by `ψ`. (Fix the values of the
variables before `u`. For the value of `u` that makes `ℓ` false, `ψ` holds in every play of the
rest of the prefix; since `ψ` ignores the existential moves there, it holds for every
assignment of the remaining universal variables, hence also in the plays for the other value
of `u`.)

`reduceList` applies this to a clause: with `A` the union of the masks of its literals
(`clauseMask`: the variables in the cone of a gate literal, and an existential variable
itself), a literal of a universal variable `u` is removed if `u` is not in `A` and no
existential variable in `A` is quantified after `u`. `reduceList_sound` is its soundness.
-/
import QlrupChecker.Cone

namespace Qlrup

open Qbf Qcir

/-! ## Reduction for functions -/

/-- `ψ` takes the same value on assignments that agree outside `X`. -/
def Indep (X : Var → Prop) (ψ : Assignment → Bool) : Prop :=
  ∀ τ τ' : Assignment, (∀ v, ¬ X v → τ v = τ' v) → ψ τ = ψ τ'

theorem evalPrefixF_mono {f g : Assignment → Bool} (h : ∀ σ, f σ = true → g σ = true) :
    ∀ (p : Prefix) (σ : Assignment), evalPrefixF p σ f → evalPrefixF p σ g
  | [], σ, he => h σ he
  | (.ex, x) :: p, σ, he => by
      obtain ⟨b, hb⟩ := he
      exact ⟨b, evalPrefixF_mono h p _ hb⟩
  | (.all, x) :: p, σ, he => fun b => evalPrefixF_mono h p _ (he b)

theorem not_evalPrefixF_of_false {f : Assignment → Bool} (h : ∀ σ, f σ = false) :
    ∀ (p : Prefix) (σ : Assignment), ¬ evalPrefixF p σ f
  | [], σ, he => by simp [evalPrefixF, h σ] at he
  | (.ex, x) :: p, σ, he => by
      obtain ⟨b, hb⟩ := he
      exact not_evalPrefixF_of_false h p _ hb
  | (.all, x) :: p, σ, he => not_evalPrefixF_of_false h p _ (he true)

/-- The part of the prefix after `u`: `τ'` is a play with `ℓ` false, `τ` any play that differs
from it only in `X`. -/
theorem reduce_inner {X : Var → Prop} {ψ f : Assignment → Bool} {u : Nat} {ℓ : Lit}
    (hind : Indep X ψ) (hℓ : ℓ.1 = u)
    (hf : ∀ τ, f τ = true → ψ τ = true ∨ litVal τ ℓ = true) :
    ∀ (qs : List Quant) (k : Nat) (τ τ' : Assignment), u < k →
      (∀ i, qs[i]? = some Quant.ex → X (k + i)) →
      (∀ v, ¬ X v → τ v = τ' v) → τ' u = !ℓ.2 →
      evalPrefixF (prefixFrom k qs) τ' f → evalPrefixF (prefixFrom k qs) τ f →
      evalPrefixF (prefixFrom k qs) τ (fun t => f t && ψ t)
  | [], k, τ, τ', _, _, hag, hu, he', he => by
      simp only [prefixFrom, evalPrefixF] at he' he ⊢
      have hψ' : ψ τ' = true := by
        rcases hf τ' he' with h | h
        · exact h
        · simp only [litVal, hℓ, hu] at h
          cases hb : ℓ.2 <;> simp [hb] at h
      rw [he, hind τ τ' hag, hψ']; rfl
  | qt :: qs, k, τ, τ', hk, hex, hag, hu, he', he => by
      have hex' : ∀ i, qs[i]? = some Quant.ex → X (k + 1 + i) := by
        intro i hi
        have := hex (i + 1) (by simpa using hi)
        have e : k + 1 + i = k + (i + 1) := by vomega
        rw [e]; exact this
      have hset : ∀ b : Bool, (τ'[k ↦ b]) u = !ℓ.2 := by
        intro b
        rw [Assignment.set_other _ _ (by vomega)]; exact hu
      cases qt with
      | ex =>
          simp only [prefixFrom, evalPrefixF] at he' he ⊢
          obtain ⟨b', hb'⟩ := he'
          obtain ⟨b, hb⟩ := he
          refine ⟨b, reduce_inner hind hℓ hf qs (k + 1) _ _ (by vomega) hex' ?_ (hset b') hb' hb⟩
          intro v hv
          have hvk : v ≠ k := by
            rintro rfl
            exact hv (by simpa using hex 0 rfl)
          rw [Assignment.set_other _ _ hvk, Assignment.set_other _ _ hvk]
          exact hag v hv
      | all =>
          simp only [prefixFrom, evalPrefixF] at he' he ⊢
          intro b
          refine reduce_inner hind hℓ hf qs (k + 1) _ _ (by vomega) hex' ?_ (hset b) (he' b) (he b)
          intro v hv
          by_cases hvk : v = k
          · subst hvk; simp
          · rw [Assignment.set_other _ _ hvk, Assignment.set_other _ _ hvk]
            exact hag v hv

/-- The part of the prefix up to `u`. -/
theorem reduce_outer {X : Var → Prop} {ψ f : Assignment → Bool} {u : Nat} {ℓ : Lit}
    (hind : Indep X ψ) (hXu : X u) (hℓ : ℓ.1 = u)
    (hf : ∀ τ, f τ = true → ψ τ = true ∨ litVal τ ℓ = true) :
    ∀ (qs : List Quant) (k : Nat) (σ : Assignment), k ≤ u →
      qs[u - k]? = some Quant.all →
      (∀ i, u < k + i → qs[i]? = some Quant.ex → X (k + i)) →
      evalPrefixF (prefixFrom k qs) σ f →
      evalPrefixF (prefixFrom k qs) σ (fun t => f t && ψ t)
  | [], k, σ, _, hq, _, _ => by simp at hq
  | qt :: qs, k, σ, hk, hq, hex, he => by
      by_cases hku : k = u
      · subst hku
        obtain rfl : qt = Quant.all := by simpa using hq
        simp only [prefixFrom, evalPrefixF] at he ⊢
        intro b
        refine reduce_inner hind hℓ hf qs (k + 1) _ (σ[k ↦ !ℓ.2]) (by vomega) ?_ ?_ ?_
          (he (!ℓ.2)) (he b)
        · intro i hi
          have := hex (i + 1) (by vomega) (by simpa using hi)
          have e : k + 1 + i = k + (i + 1) := by vomega
          rw [e]; exact this
        · intro v hv
          have hvk : v ≠ k := by rintro rfl; exact hv hXu
          rw [Assignment.set_other _ _ hvk, Assignment.set_other _ _ hvk]
        · simp
      · have hq' : qs[u - (k + 1)]? = some Quant.all := by
          have e : u - k = (u - (k + 1)) + 1 := by vomega
          rw [e] at hq
          simpa using hq
        have hex' : ∀ i, u < k + 1 + i → qs[i]? = some Quant.ex → X (k + 1 + i) := by
          intro i hlt hi
          have := hex (i + 1) (by vomega) (by simpa using hi)
          have e : k + 1 + i = k + (i + 1) := by vomega
          rw [e]; exact this
        cases qt with
        | ex =>
            simp only [prefixFrom, evalPrefixF] at he ⊢
            obtain ⟨b, hb⟩ := he
            exact ⟨b, reduce_outer hind hXu hℓ hf qs (k + 1) _ (by vomega) hq' hex' hb⟩
        | all =>
            simp only [prefixFrom, evalPrefixF] at he ⊢
            intro b
            exact reduce_outer hind hXu hℓ hf qs (k + 1) _ (by vomega) hq' hex' (he b)

/-- The variables a reduced clause must not depend on: `u`, and the existential variables
after it. -/
def Blocked (q : Qcir) (u : Nat) (v : Var) : Prop :=
  v = u ∨ (u < v ∧ q.quants[v - 1]? = some Quant.ex)

/-- Universal reduction: if `f` implies `ψ ∨ ℓ` for a literal `ℓ` of the universal variable `u`
and `ψ` does not depend on `u` or on existential variables after `u`, then `f` can be
strengthened by `ψ`. -/
theorem evalPrefixF_reduce {q : Qcir} {u : Nat} (hu1 : 1 ≤ u)
    (huq : q.quants[u - 1]? = some Quant.all) {ψ f : Assignment → Bool} {ℓ : Lit}
    (hℓ : ℓ.1 = u) (hind : Indep (Blocked q u) ψ)
    (hf : ∀ τ, f τ = true → ψ τ = true ∨ litVal τ ℓ = true) (σ : Assignment)
    (he : evalPrefixF q.pre σ f) : evalPrefixF q.pre σ (fun t => f t && ψ t) := by
  refine reduce_outer hind (Or.inl rfl) hℓ hf q.quants.toList 1 σ hu1 ?_ ?_ he
  · rw [Array.getElem?_toList]; exact huq
  · intro i hlt hi
    refine Or.inr ⟨hlt, ?_⟩
    rw [Array.getElem?_toList] at hi
    have e : 1 + i - 1 = i := by vomega
    rw [e]; exact hi

/-! ## Reduction of clauses -/

/-- The clause `A` does not contain complementary literals. -/
def NoTautL (A : List Lit) : Prop := ∀ l, l ∈ A → negLit l ∉ A

def isExVar (q : Qcir) (v : Nat) : Bool := decide (1 ≤ v) && q.quants[v - 1]? == some Quant.ex

def isUnivVar (q : Qcir) (v : Nat) : Bool :=
  decide (1 ≤ v) && q.quants[v - 1]? == some Quant.all

/-- The variables the value of a literal depends on, except that a universal variable is left
out: another literal of the clause on a universal variable never keeps one from being
reduced. -/
def litMask (q : Qcir) (c : Cones) (l : Lit) : Nat :=
  if l.1 ≤ q.numVars then (if isExVar q l.1 then 1 <<< l.1 else 0) else c.ofGate q l.1

def clauseMask (q : Qcir) (c : Cones) (R : List Lit) : Nat :=
  R.foldl (fun m l => m ||| litMask q c l) 0

/-- The literal is on a universal variable `u` that is in no cone of the clause with mask `A`,
and no existential variable of `A` comes after `u`. -/
def removable (q : Qcir) (c : Cones) (A : Nat) (l : Lit) : Bool :=
  isUnivVar q l.1 && !A.testBit l.1 && ((A &&& c.exMask) >>> l.1 == 0)

def reduceList (q : Qcir) (c : Cones) (R : List Lit) : List Lit :=
  let A := clauseMask q c R
  R.filter fun l => !removable q c A l

theorem testBit_foldl_litMask {q : Qcir} {c : Cones} {v : Nat} :
    ∀ (R : List Lit) (m : Nat),
      (m.testBit v = true ∨ ∃ l ∈ R, (litMask q c l).testBit v = true) →
      (R.foldl (fun m l => m ||| litMask q c l) m).testBit v = true
  | [], m, h => by
      rcases h with h | ⟨l, hl, _⟩
      · exact h
      · cases hl
  | x :: R, m, h => by
      simp only [List.foldl_cons]
      refine testBit_foldl_litMask R _ ?_
      rcases h with h | ⟨l, hl, hb⟩
      · exact Or.inl (by rw [Nat.testBit_or, h, Bool.true_or])
      · rcases List.mem_cons.mp hl with rfl | hl
        · exact Or.inl (by rw [Nat.testBit_or, hb, Bool.or_true])
        · exact Or.inr ⟨l, hl, hb⟩

theorem testBit_clauseMask {q : Qcir} {c : Cones} {R : List Lit} {l : Lit} (hl : l ∈ R)
    {v : Nat} (h : (litMask q c l).testBit v = true) : (clauseMask q c R).testBit v = true :=
  testBit_foldl_litMask R 0 (Or.inr ⟨l, hl, h⟩)

theorem isUnivVar_spec {q : Qcir} {v : Nat} (h : isUnivVar q v = true) :
    1 ≤ v ∧ q.quants[v - 1]? = some Quant.all ∧ v ≤ q.numVars := by
  simp only [isUnivVar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨h.1, h.2, ?_⟩
  have := (Array.getElem?_eq_some_iff.mp h.2).1
  simp only [numVars]
  vomega

/-- No existential variable of the mask comes after the variable of a removable literal. -/
theorem no_ex_after {q : Qcir} {c : Cones} (hok : conesOk q c = true) {A : Nat} {l : Lit}
    (hrem : removable q c A l = true) {v : Nat} (hA : A.testBit v = true) (hlt : l.1 < v)
    (hex : q.quants[v - 1]? = some Quant.ex) : False := by
  simp only [removable, Bool.and_eq_true, beq_iff_eq] at hrem
  have h0 := hrem.2
  have hE := conesOk_ex hok hex
  have e1 : v - 1 + 1 = v := by vomega
  rw [e1] at hE
  have hbit : ((A &&& c.exMask) >>> l.1).testBit (v - l.1) = true := by
    have e2 : l.1 + (v - l.1) = v := by vomega
    rw [Nat.testBit_shiftRight, e2, Nat.testBit_and, hA, hE]; rfl
  rw [h0] at hbit
  simp at hbit

/-- The value of another literal of the clause does not depend on the blocked variables. -/
theorem lit_indep {q : Qcir} (hwf : q.wf = true) {c : Cones} (hok : conesOk q c = true)
    {R : List Lit} {l : Lit} (hrem : removable q c (clauseMask q c R) l = true) {l' : Lit}
    (hl' : l' ∈ R) (hne : l'.1 ≠ l.1) {τ τ' : Assignment}
    (hag : ∀ v, ¬ Blocked q l.1 v → τ v = τ' v) :
    litVal (q.extend τ) l' = litVal (q.extend τ') l' := by
  refine litVal_congr ?_
  have hsub : ∀ v, (litMask q c l').testBit v = true → (clauseMask q c R).testBit v = true :=
    fun v h => testBit_clauseMask hl' h
  have hrem' := hrem
  simp only [removable, Bool.and_eq_true, Bool.not_eq_true'] at hrem'
  obtain ⟨hu1, huq, hun⟩ := isUnivVar_spec hrem'.1.1
  have hnotA := hrem'.1.2
  by_cases hv : l'.1 ≤ q.numVars
  · rw [extend_var q τ hv, extend_var q τ' hv]
    refine hag _ ?_
    rintro (h | ⟨hlt, hex⟩)
    · exact hne h
    · refine no_ex_after hok hrem (hsub _ ?_) hlt hex
      have hisex : isExVar q l'.1 = true := by
        simp only [isExVar, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        exact ⟨by vomega, hex⟩
      simp only [litMask, hv, ite_true, hisex]
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self]
  · have hmask : litMask q c l' = c.mask (l'.1 - (q.numVars + 1)) := by
      simp only [litMask, hv, ite_false, Cones.ofGate]
    by_cases hi : l'.1 - (q.numVars + 1) < q.gates.size
    · have hg : q.gates[l'.1 - (q.numVars + 1)]? = some q.gates[l'.1 - (q.numVars + 1)] :=
        Array.getElem?_eq_getElem hi
      have := extend_congr_mask hwf hok (σ₁ := τ) (σ₂ := τ') _ _ hg fun v _ hbit => by
        refine hag v ?_
        have hAv : (clauseMask q c R).testBit v = true := hsub v (by rw [hmask]; exact hbit)
        rintro (h | ⟨hlt, hex⟩)
        · rw [h, hnotA] at hAv; cases hAv
        · exact no_ex_after hok hrem hAv hlt hex
      have e : q.numVars + 1 + (l'.1 - (q.numVars + 1)) = l'.1 := by vomega
      rw [e] at this
      exact this
    · have hb : q.maxVar < l'.1 := by simp only [maxVar]; vomega
      rw [extend_beyond q τ hb, extend_beyond q τ' hb]
      refine hag _ ?_
      rintro (h | ⟨_, hex⟩)
      · exact hne h
      · have := (Array.getElem?_eq_some_iff.mp hex).1
        simp only [numVars] at hv
        vomega

theorem any_congr_mem {α : Type} {L : List α} {p p' : α → Bool} (h : ∀ x ∈ L, p x = p' x) :
    L.any p = L.any p' := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, hx, h x hx ▸ hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, hx, (h x hx).symm ▸ hp⟩⟩

/-- Removing removable literals one after the other. -/
theorem reduce_seq {q : Qcir} (hwf : q.wf = true) {c : Cones} (hok : conesOk q c = true)
    {C : List Lit} (hnt : NoTautL C) {σ₀ : Assignment} :
    ∀ (us D : List Lit) (f : Assignment → Bool), (∀ l ∈ D, l ∈ C) →
      (∀ l ∈ us, l ∈ C ∧ removable q c (clauseMask q c C) l = true) →
      evalPrefixF q.pre σ₀ f →
      (∀ σ, f σ = true → CNF.Clause.eval (q.extend σ) D = true) →
      ∃ f' : Assignment → Bool, evalPrefixF q.pre σ₀ f' ∧ (∀ σ, f' σ = true → f σ = true) ∧
        ∀ σ, f' σ = true →
          CNF.Clause.eval (q.extend σ) (D.filter fun x => !us.contains x) = true
  | [], D, f, _, _, hf, hD => by
      refine ⟨f, hf, fun _ h => h, fun σ hσ => ?_⟩
      obtain ⟨x, hx, hxσ⟩ := clause_eval_iff.mp (hD σ hσ)
      exact clause_eval_iff.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simp⟩, hxσ⟩
  | l :: us, D, f, hDC, hus, hf, hD => by
      obtain ⟨hlC, hrem⟩ := hus l List.mem_cons_self
      have hrem' := hrem
      simp only [removable, Bool.and_eq_true] at hrem'
      obtain ⟨hu1, huq, hun⟩ := isUnivVar_spec hrem'.1.1
      let D₁ := D.filter fun x => x != l
      let ψ : Assignment → Bool := fun σ => CNF.Clause.eval (q.extend σ) D₁
      have hD₁ : ∀ x ∈ D₁, x ∈ D ∧ x ≠ l := by
        intro x hx
        have := List.mem_filter.mp hx
        exact ⟨this.1, by simpa using this.2⟩
      have hind : Indep (Blocked q l.1) ψ := by
        intro τ τ' hag
        show CNF.Clause.eval (q.extend τ) D₁ = CNF.Clause.eval (q.extend τ') D₁
        rw [clause_eval_eq, clause_eval_eq]
        refine any_congr_mem fun x hx => ?_
        obtain ⟨hxD, hxl⟩ := hD₁ x hx
        refine lit_indep hwf hok hrem (hDC x hxD) ?_ hag
        intro heq
        -- A literal on the same variable is the complement, which is not in the clause.
        have : x = negLit l := by
          obtain ⟨xv, xb⟩ := x
          obtain ⟨lv, lb⟩ := l
          simp only at heq
          subst heq
          have hb : xb ≠ lb := fun h => hxl (by rw [h])
          simp only [negLit, Prod.mk.injEq, true_and]
          cases xb <;> cases lb <;> simp_all
        exact hnt l hlC (this ▸ hDC x hxD)
      have hf' : ∀ τ, f τ = true → ψ τ = true ∨ litVal τ l = true := by
        intro τ hτ
        obtain ⟨x, hx, hxτ⟩ := clause_eval_iff.mp (hD τ hτ)
        by_cases hxl : x = l
        · subst hxl
          refine Or.inr ?_
          rw [extend_var q τ hun] at hxτ
          simp [litVal, hxτ]
        · exact Or.inl (clause_eval_iff.mpr ⟨x, List.mem_filter.mpr ⟨hx, by simpa using hxl⟩, hxτ⟩)
      have hstep := evalPrefixF_reduce hu1 huq rfl hind hf' σ₀ hf
      obtain ⟨f', hf'e, himp, hfin⟩ := reduce_seq hwf hok hnt us D₁ (fun t => f t && ψ t)
        (fun x hx => hDC x (hD₁ x hx).1) (fun x hx => hus x (List.mem_cons_of_mem _ hx)) hstep
        (fun σ hσ => by
          simp only [Bool.and_eq_true] at hσ
          exact hσ.2)
      refine ⟨f', hf'e, fun σ hσ => ?_, fun σ hσ => ?_⟩
      · have := himp σ hσ
        simp only [Bool.and_eq_true] at this
        exact this.1
      · obtain ⟨x, hx, hxσ⟩ := clause_eval_iff.mp (hfin σ hσ)
        refine clause_eval_iff.mpr ⟨x, ?_, hxσ⟩
        obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
        obtain ⟨hxD, hxl⟩ := hD₁ x hx1
        refine List.mem_filter.mpr ⟨hxD, ?_⟩
        simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
          List.mem_cons, not_or] at hx2 ⊢
        exact ⟨hxl, hx2⟩

/-- Soundness of reduction: a function that implies the clause can be strengthened to one that
implies the reduced clause. -/
theorem reduceList_sound {q : Qcir} (hwf : q.wf = true) {c : Cones} (hok : conesOk q c = true)
    {C : List Lit} (hnt : NoTautL C) {σ₀ : Assignment} {f : Assignment → Bool}
    (hf : evalPrefixF q.pre σ₀ f)
    (hC : ∀ σ, f σ = true → CNF.Clause.eval (q.extend σ) C = true) :
    ∃ f' : Assignment → Bool, evalPrefixF q.pre σ₀ f' ∧ (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → CNF.Clause.eval (q.extend σ) (reduceList q c C) = true := by
  obtain ⟨f', hf', himp, hfin⟩ := reduce_seq hwf hok hnt
    (C.filter fun l => removable q c (clauseMask q c C) l) C f (fun _ h => h)
    (fun l hl => by
      have := List.mem_filter.mp hl
      exact ⟨this.1, this.2⟩) hf hC
  refine ⟨f', hf', himp, fun σ hσ => ?_⟩
  obtain ⟨x, hx, hxσ⟩ := clause_eval_iff.mp (hfin σ hσ)
  refine clause_eval_iff.mpr ⟨x, ?_, hxσ⟩
  obtain ⟨hxC, hxn⟩ := List.mem_filter.mp hx
  refine List.mem_filter.mpr ⟨hxC, ?_⟩
  cases hr : removable q c (clauseMask q c C) x
  · rfl
  · have : x ∈ C.filter fun l => removable q c (clauseMask q c C) l :=
      List.mem_filter.mpr ⟨hxC, hr⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hxn
    exact absurd this hxn

end Qlrup
