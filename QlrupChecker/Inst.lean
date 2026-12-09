/-
# QlrupChecker.Inst — instantiation (proved)

The instance of a clause `K` under an assignment `α`: the literals that `α` makes false,
together with the images of the literals of `K`. It follows from `K`, since in a play in which
`α` holds every literal has the value of its image, and in any other play one of the first
literals is true. Reduction is then the ordinary one (`instOk_sound`).

Also: the invariant survives a new gate (`Inv.addGate`), provided the clauses of the database
are over the variables and gates there are (`DbRange`).
-/
import QlrupChecker.Image

namespace Qlrup

open Qbf Qcir

/-- The clauses of the database are over the variables and gates up to `n`. -/
def DbRange (n : Nat) (db : Db) : Prop :=
  ∀ (id : Nat) (C : List Lit), db[id]? = some C → ∀ l ∈ C, l.1 ≤ n

theorem DbRange.empty (n : Nat) : DbRange n ∅ := fun id C h => by simp at h

theorem DbRange.mono {n m : Nat} {db : Db} (h : DbRange n db) (hnm : n ≤ m) : DbRange m db :=
  fun id C hC l hl => Nat.le_trans (h id C hC l hl) hnm

theorem DbRange.insert {n : Nat} {db : Db} (h : DbRange n db) {id : Nat} {C : List Lit}
    (hC : ∀ l ∈ C, l.1 ≤ n) : DbRange n (db.insert id C) := by
  intro id' C' hC'
  rw [Std.HashMap.getElem?_insert] at hC'
  split at hC'
  · cases hC'; exact hC
  · exact h id' C' hC'

theorem DbRange.erase {n : Nat} {db : Db} (h : DbRange n db) (id : Nat) :
    DbRange n (db.erase id) := by
  intro id' C' hC'
  rw [Std.HashMap.getElem?_erase] at hC'
  split at hC'
  · cases hC'
  · exact h id' C' hC'

theorem DbRange.eraseMany {n : Nat} (ids : List Nat) :
    ∀ {db : Db}, DbRange n db → DbRange n (ids.foldl (fun db id => db.erase id) db) := by
  induction ids with
  | nil => intro db h; exact h
  | cons id ids ih => intro db h; exact ih (h.erase id)

/-- The executable test for a new clause. -/
def inRange (n : Nat) (C : List Lit) : Bool := C.all fun l => decide (l.1 ≤ n)

theorem inRange_spec {n : Nat} {C : List Lit} (h : inRange n C = true) : ∀ l ∈ C, l.1 ≤ n := by
  simpa [inRange] using h

/-! ## A new gate -/

theorem Inv.addGate {q : Qcir} {cones cones' : Cones} {db : Db} (g : Gate) (hwf : q.wf = true)
    (hinv : Inv { q := q, cones := cones } db) (hrange : DbRange q.maxVar db) :
    Inv { q := q.addGate g, cones := cones' } db := by
  intro hT
  obtain ⟨f, hf, himp, hdb⟩ := hinv ((addGate_true g hwf).mp hT)
  refine ⟨f, hf, fun σ hσ => ?_, fun id C hC => ⟨(hdb id C hC).1, fun σ hσ => ?_⟩⟩
  · show (q.addGate g).matrix σ = true
    rw [addGate_matrix g hwf]; exact himp σ hσ
  · show CNF.Clause.eval ((q.addGate g).extend σ) C = true
    rw [addGate_clause_eval q g σ (hrange id C hC)]
    exact (hdb id C hC).2 σ hσ

/-! ## Instances -/

/-- The literals of the instance of `K`, before reduction; `none` if the image of a literal is
unknown or true. -/
def instLits (q : Qcir) (α : Alpha) (imgs : Array Img) (K : List Lit) : Option (List Lit) :=
  let ims := K.map (imgLit q α imgs)
  if ims.contains .unknown || ims.contains (.const true) then none
  else some (α.toList.map (fun p => (p.1, !p.2)) ++ litsOf ims)

/-- No two literals of the set are complementary. -/
def noTautSet (R : LitSet) : Bool := R.toList.all fun l => !R.contains (negLit l)

theorem noTaut_of_noTautSet {R : LitSet} (h : noTautSet R = true) : NoTaut R := by
  intro l hl hl'
  have := List.all_eq_true.mp h l (Std.HashSet.mem_toList.mpr hl)
  simp only [Bool.not_eq_true', Std.HashSet.contains_eq_false_iff_not_mem] at this
  exact this hl'

/-- The clause `C` contains the reduced instance of the clause `premise` under `α`. -/
def instOk (c : Ctx) (db : Db) (α : Alpha) (imgs : Array Img) (C : List Lit) (premise : Nat) :
    Bool :=
  match db[premise]? with
  | none => false
  | some K =>
    inRange c.q.maxVar K &&
    match instLits c.q α imgs K with
    | none => false
    | some L =>
      let R : LitSet := Std.HashSet.ofList L
      let cs := Std.HashSet.ofList C
      noTautSet R && (reduceSet c R).toList.all (fun l => cs.contains l) && noTautB C cs

/-- The keys of the assignment are variables. -/
def AlphaOk (q : Qcir) (α : Alpha) : Prop := ∀ v b, α[v]? = some b → v ≤ q.numVars

def alphaOk (q : Qcir) (α : Alpha) : Bool := α.toList.all fun p => decide (p.1 ≤ q.numVars)

theorem alphaOk_spec {q : Qcir} {α : Alpha} (h : alphaOk q α = true) : AlphaOk q α := by
  intro v b hv
  have := List.all_eq_true.mp h (v, b) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hv)
  simpa using this

/-- The instance before reduction follows from the premise. -/
theorem instLits_sat {q : Qcir} {α : Alpha} {imgs : Array Img} (hα : AlphaOk q α)
    (himgs : ImgsOk q α imgs) {K L : List Lit} (hK : ∀ l ∈ K, l.1 ≤ q.maxVar)
    (h : instLits q α imgs K = some L) {σ : Assignment}
    (hσ : CNF.Clause.eval (q.extend σ) K = true) :
    SatBy (q.extend σ) (Std.HashSet.ofList L) := by
  unfold instLits at h
  simp only at h
  split at h
  · cases h
  · rename_i hbad
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.contains_eq_mem,
      decide_eq_false_iff_not] at hbad
    obtain ⟨hunk, htrue⟩ := hbad
    simp only [Option.some.injEq] at h
    subst h
    by_cases hh : Holds α σ
    · obtain ⟨l, hl, hlτ⟩ := clause_eval_iff.mp hσ
      have hmem : imgLit q α imgs l ∈ K.map (imgLit q α imgs) := List.mem_map_of_mem hl
      have hne : imgLit q α imgs l ≠ .unknown := fun e => hunk (e ▸ hmem)
      have hval := (imgLit_ok himgs (hK l hl) hne).2 σ hh
      have hlv : litVal (q.extend σ) l = true := by simpa [litVal] using hlτ
      rw [hlv] at hval
      cases him : imgLit q α imgs l with
      | const b =>
          rw [him] at hval hmem
          simp only [Img.val] at hval
          subst hval
          exact absurd hmem htrue
      | lit l' =>
          rw [him] at hval hmem
          refine ⟨l', ?_, ?_⟩
          · rw [Std.HashSet.mem_ofList]
            simp only [List.contains_eq_mem, List.mem_append, decide_eq_true_eq]
            exact Or.inr (mem_litsOf.mpr hmem)
          · have : litVal (q.extend σ) l' = true := hval.symm
            simpa [litVal] using this
      | unknown => exact absurd him hne
    · have : ∃ v b, α[v]? = some b ∧ σ v ≠ b := by
        apply Classical.byContradiction
        intro hno
        apply hh
        intro v b hv
        apply Classical.byContradiction
        intro hne
        exact hno ⟨v, b, hv, hne⟩
      obtain ⟨v, b, hv, hne⟩ := this
      refine ⟨(v, !b), ?_, ?_⟩
      · rw [Std.HashSet.mem_ofList]
        simp only [List.contains_eq_mem, List.mem_append, decide_eq_true_eq]
        refine Or.inl (List.mem_map.mpr ⟨(v, b), ?_, rfl⟩)
        exact Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hv
      · show q.extend σ v = !b
        rw [extend_var q σ (hα v b hv)]
        cases hb : b <;> cases hs : σ v <;> simp_all

theorem instOk_sound {c : Ctx} (hc : c.Valid) {db : Db} {α : Alpha} {imgs : Array Img}
    (hα : AlphaOk c.q α) (himgs : ImgsOk c.q α imgs) {σ₀ : Assignment}
    {f : Assignment → Bool} {C : List Lit} {premise : Nat} (hf : evalPrefixF c.q.pre σ₀ f)
    (hdb : DbOk c.q f db) (h : instOk c db α imgs C premise = true) :
    NoTautL C ∧ ∃ f' : Assignment → Bool, evalPrefixF c.q.pre σ₀ f' ∧
      (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → CNF.Clause.eval (c.q.extend σ) C = true := by
  unfold instOk at h
  split at h
  · cases h
  · rename_i K hK
    simp only [Bool.and_eq_true] at h
    obtain ⟨hrange, h⟩ := h
    split at h
    · cases h
    · rename_i L hL
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hnt, hsub⟩, hntC⟩ := h
      have hR : ∀ σ, f σ = true → SatBy (c.q.extend σ) (Std.HashSet.ofList L) :=
        fun σ hσ => instLits_sat hα himgs (inRange_spec hrange) hL ((hdb premise K hK).2 σ hσ)
      obtain ⟨f', hf', himp, hlast⟩ := reduceSet_sound hc (noTaut_of_noTautSet hnt) hf hR
      refine ⟨noTautL_of_noTautB hntC, f', hf', himp, fun σ hσ => ?_⟩
      obtain ⟨l, hl, hlσ⟩ := hlast σ hσ
      have := List.all_eq_true.mp hsub l (Std.HashSet.mem_toList.mpr hl)
      simp only [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq] at this
      exact clause_eval_iff.mpr ⟨l, this, hlσ⟩

theorem Inv.addInst {c : Ctx} (hc : c.Valid) {db : Db} (hinv : Inv c db) {α : Alpha}
    {imgs : Array Img} (hα : AlphaOk c.q α) (himgs : ImgsOk c.q α imgs)
    (id : Nat) {C : List Lit} {premise : Nat} (h : instOk c db α imgs C premise = true) :
    Inv c (db.insert id C) := by
  intro hT
  obtain ⟨f, hf, himp, hdb⟩ := hinv hT
  obtain ⟨hnt, f', hf', himp', hC⟩ := instOk_sound hc hα himgs hf hdb h
  exact ⟨f', hf', fun σ hσ => himp σ (himp' σ hσ), (hdb.mono himp').insert hnt hC⟩

/-- If the empty clause is an instance, `q` is false. -/
theorem refuted_inst {c : Ctx} (hc : c.Valid) {db : Db} (hinv : Inv c db) {α : Alpha}
    {imgs : Array Img} (hα : AlphaOk c.q α) (himgs : ImgsOk c.q α imgs) {premise : Nat}
    (h : instOk c db α imgs ([] : List Lit) premise = true) : ¬ c.q.True := by
  intro hT
  obtain ⟨f, hf, _, hdb⟩ := hinv hT
  obtain ⟨_, f', hf', _, hC⟩ := instOk_sound hc hα himgs hf hdb h
  refine not_evalPrefixF_of_false (fun σ => ?_) _ _ hf'
  cases hσ : f' σ
  · rfl
  · have := hC σ hσ
    simp at this

end Qlrup
