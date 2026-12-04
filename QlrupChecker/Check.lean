/-
# QlrupChecker.Check — checking proof steps (proved)

A database of clauses over the variables and gates of a formula `q`, the checks for original
and derived clauses, and the invariant they maintain (`Inv`): if `q` is true, then there is a
function `f` of the variables such that the formula with matrix `f` is true, `f` implies the
matrix of `q`, and `f` implies every clause in the database, read with the gates at their
values. In particular, the empty clause cannot be derived if `q` is true (`refuted_sound`).
-/
import QlrupChecker.Derive
import Std.Data.HashMap

namespace Qlrup

open Qbf Qcir

/-- The clauses that have been added and not deleted, by identifier. -/
abbrev Db := Std.HashMap Nat (List Lit)

/-- The clauses in the database do not contain complementary literals and follow from `f`,
with the gates at their values. -/
def DbOk (q : Qcir) (f : Assignment → Bool) (db : Db) : Prop :=
  ∀ (id : Nat) (C : List Lit), db[id]? = some C →
    NoTautL C ∧ ∀ σ, f σ = true → CNF.Clause.eval (q.extend σ) C = true

theorem DbOk.mono {q : Qcir} {f f' : Assignment → Bool} {db : Db} (h : DbOk q f db)
    (himp : ∀ σ, f' σ = true → f σ = true) : DbOk q f' db :=
  fun id C hC => ⟨(h id C hC).1, fun σ hσ => (h id C hC).2 σ (himp σ hσ)⟩

theorem DbOk.insert {q : Qcir} {f : Assignment → Bool} {db : Db} (h : DbOk q f db) {id : Nat}
    {C : List Lit} (hnt : NoTautL C)
    (hC : ∀ σ, f σ = true → CNF.Clause.eval (q.extend σ) C = true) :
    DbOk q f (db.insert id C) := by
  intro id' C' hC'
  rw [Std.HashMap.getElem?_insert] at hC'
  split at hC'
  · cases hC'; exact ⟨hnt, hC⟩
  · exact h id' C' hC'

theorem DbOk.erase {q : Qcir} {f : Assignment → Bool} {db : Db} (h : DbOk q f db) (id : Nat) :
    DbOk q f (db.erase id) := by
  intro id' C' hC'
  rw [Std.HashMap.getElem?_erase] at hC'
  split at hC'
  · cases hC'
  · exact h id' C' hC'

theorem DbOk.eraseMany {q : Qcir} {f : Assignment → Bool} (ids : List Nat) :
    ∀ {db : Db}, DbOk q f db → DbOk q f (ids.foldl (fun db id => db.erase id) db) := by
  induction ids with
  | nil => intro db h; exact h
  | cons id ids ih => intro db h; exact ih (h.erase id)

/-! ## Derived clauses -/

/-- Reduces `R` if `eager` is set. -/
def reduceIf (c : Ctx) (eager : Bool) (R : LitSet) : LitSet :=
  if eager then reduceSet c R else R

theorem reduceIf_noTaut {c : Ctx} {eager : Bool} {R : LitSet} (h : NoTaut R) :
    NoTaut (reduceIf c eager R) := by
  unfold reduceIf
  split
  · exact reduceSet_noTaut h
  · exact h

theorem reduceIf_sound {c : Ctx} (hc : c.Valid) (eager : Bool) {R : LitSet} (hnt : NoTaut R)
    {σ₀ : Assignment} {f : Assignment → Bool} (hf : evalPrefixF c.q.pre σ₀ f)
    (hR : ∀ σ, f σ = true → SatBy (c.q.extend σ) R) :
    ∃ f' : Assignment → Bool, evalPrefixF c.q.pre σ₀ f' ∧ (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → SatBy (c.q.extend σ) (reduceIf c eager R) := by
  unfold reduceIf
  split
  · exact reduceSet_sound hc hnt hf hR
  · exact ⟨f, hf, fun _ h => h, hR⟩

/-- Resolves `R` with the clauses `as`, in this order, reducing after each step if `eager` is
set. -/
def chain (c : Ctx) (eager : Bool) (db : Db) : LitSet → List Nat → Option LitSet
  | R, [] => some R
  | R, a :: as =>
    match db[a]? with
    | none => none
    | some A =>
      match resolveStep R A with
      | none => none
      | some R' => chain c eager db (reduceIf c eager R') as

theorem chain_sound {c : Ctx} (hc : c.Valid) {eager : Bool} {db : Db} {σ₀ : Assignment} :
    ∀ (as : List Nat) (R : LitSet) (f : Assignment → Bool) {R' : LitSet},
      evalPrefixF c.q.pre σ₀ f → DbOk c.q f db → NoTaut R →
      (∀ σ, f σ = true → SatBy (c.q.extend σ) R) →
      chain c eager db R as = some R' →
      NoTaut R' ∧
      ∃ f' : Assignment → Bool, evalPrefixF c.q.pre σ₀ f' ∧
        (∀ σ, f' σ = true → f σ = true) ∧ ∀ σ, f' σ = true → SatBy (c.q.extend σ) R'
  | [], R, f, R', hf, _, hnt, hR, h => by
      simp only [chain, Option.some.injEq] at h
      subst h
      exact ⟨hnt, f, hf, fun _ h => h, hR⟩
  | a :: as, R, f, R', hf, hdb, hnt, hR, h => by
      simp only [chain] at h
      split at h
      · cases h
      · rename_i A hA
        split at h
        · cases h
        · rename_i R₁ hres
          obtain ⟨hAnt, hAsat⟩ := hdb a A hA
          have hnt₁ : NoTaut R₁ := resolveStep_noTaut hres hnt hAnt
          have hR₁ : ∀ σ, f σ = true → SatBy (c.q.extend σ) R₁ :=
            fun σ hσ => resolveStep_sat hres (hR σ hσ) (hAsat σ hσ)
          obtain ⟨f₁, hf₁, himp₁, hred⟩ := reduceIf_sound hc eager hnt₁ hf hR₁
          obtain ⟨hnt', f₂, hf₂, himp₂, hfin⟩ :=
            chain_sound hc as _ f₁ hf₁ (hdb.mono himp₁) (reduceIf_noTaut hnt₁) hred h
          exact ⟨hnt', f₂, hf₂, fun σ hσ => himp₁ σ (himp₂ σ hσ), hfin⟩

/-- The clause does not contain complementary literals; `cs` is its set of literals. -/
def noTautB (C : List Lit) (cs : LitSet) : Bool := C.all fun l => !cs.contains (negLit l)

theorem noTautL_of_noTautB {C : List Lit} (h : noTautB C (Std.HashSet.ofList C) = true) :
    NoTautL C := by
  intro l hl hl'
  have := List.all_eq_true.mp h l hl
  simp only [Bool.not_eq_true', Std.HashSet.contains_ofList, List.contains_eq_mem,
    decide_eq_false_iff_not] at this
  exact this hl'

/-- Checks that the clause `C` is derived from the clauses `ants` by a chain of resolution
steps followed by reduction. If `eager` is set, the first clause and every resolvent are
reduced as well. -/
def deriveWith (c : Ctx) (eager : Bool) (db : Db) (C : List Lit) (ants : List Nat) : Bool :=
  match ants with
  | [] => false
  | a :: as =>
    match db[a]? with
    | none => false
    | some A =>
      match chain c eager db (reduceIf c eager (Std.HashSet.ofList A)) as with
      | none => false
      | some R =>
        let cs := Std.HashSet.ofList C
        (reduceSet c R).toList.all (fun l => cs.contains l) && noTautB C cs

/-- Checks that the clause `C` is derived from the clauses `ants`. Reducing only at the end is
tried first, because it is cheaper: reduction takes time linear in the size of the resolvent.
Reducing after every step can succeed where this fails, since a literal that can be reduced at
some point may be blocked by literals that are added later. -/
def derive (c : Ctx) (db : Db) (C : List Lit) (ants : List Nat) : Bool :=
  deriveWith c false db C ants || deriveWith c true db C ants

theorem deriveWith_sound {c : Ctx} (hc : c.Valid) {eager : Bool} {db : Db} {σ₀ : Assignment}
    {f : Assignment → Bool} {C : List Lit} {ants : List Nat} (hf : evalPrefixF c.q.pre σ₀ f)
    (hdb : DbOk c.q f db) (h : deriveWith c eager db C ants = true) :
    NoTautL C ∧ ∃ f' : Assignment → Bool, evalPrefixF c.q.pre σ₀ f' ∧
      (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → CNF.Clause.eval (c.q.extend σ) C = true := by
  unfold deriveWith at h
  split at h
  · cases h
  · rename_i a as
    split at h
    · cases h
    · rename_i A hA
      split at h
      · cases h
      · rename_i R hchain
        simp only [Bool.and_eq_true] at h
        obtain ⟨hsub, hntC⟩ := h
        obtain ⟨hAnt, hAsat⟩ := hdb a A hA
        have hnt₀ : NoTaut (Std.HashSet.ofList A) := by
          intro l hl hl'
          exact hAnt l (by simpa using hl) (by simpa using hl')
        have hR₀ : ∀ σ, f σ = true → SatBy (c.q.extend σ) (Std.HashSet.ofList A) :=
          fun σ hσ => satBy_ofList.mpr (hAsat σ hσ)
        obtain ⟨f₁, hf₁, himp₁, hred⟩ := reduceIf_sound hc eager hnt₀ hf hR₀
        obtain ⟨hntR, f₂, hf₂, himp₂, hfin⟩ :=
          chain_sound hc as _ f₁ hf₁ (hdb.mono himp₁) (reduceIf_noTaut hnt₀) hred hchain
        obtain ⟨f₃, hf₃, himp₃, hlast⟩ := reduceSet_sound hc hntR hf₂ hfin
        refine ⟨noTautL_of_noTautB hntC, f₃, hf₃,
          fun σ hσ => himp₁ σ (himp₂ σ (himp₃ σ hσ)), ?_⟩
        intro σ hσ
        obtain ⟨l, hl, hlσ⟩ := hlast σ hσ
        have := List.all_eq_true.mp hsub l (Std.HashSet.mem_toList.mpr hl)
        simp only [Std.HashSet.contains_ofList, List.contains_eq_mem, decide_eq_true_eq] at this
        exact clause_eval_iff.mpr ⟨l, this, hlσ⟩

theorem derive_sound {c : Ctx} (hc : c.Valid) {db : Db} {σ₀ : Assignment}
    {f : Assignment → Bool} {C : List Lit} {ants : List Nat} (hf : evalPrefixF c.q.pre σ₀ f)
    (hdb : DbOk c.q f db) (h : derive c db C ants = true) :
    NoTautL C ∧ ∃ f' : Assignment → Bool, evalPrefixF c.q.pre σ₀ f' ∧
      (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → CNF.Clause.eval (c.q.extend σ) C = true := by
  simp only [derive, Bool.or_eq_true] at h
  rcases h with h | h
  · exact deriveWith_sound hc hf hdb h
  · exact deriveWith_sound hc hf hdb h

/-! ## Original clauses -/

/-- Gates with more inputs than this get a set of their inputs, so that membership can be tested
in constant time. -/
def wideGate : Nat := 16

/-- The sets of inputs of the wide gates (and empty sets for the others). -/
def mkInsets (q : Qcir) : Array LitSet :=
  q.gates.map fun g => if g.inputs.length > wideGate then Std.HashSet.ofList g.inputs else ∅

/-- `l` is an input of `g`, where `ins` is the set of inputs of `g` if `g` is wide. -/
def isInput (g : Gate) (ins : LitSet) (l : Lit) : Bool :=
  if g.inputs.length > wideGate then ins.contains l else g.inputs.contains l

/-- The clause `C`, with set of literals `cs`, contains a clause of the gate `g` with number
`gate`. Checking a clause with two literals does not go through the inputs of the gate. -/
def gateOk (g : Gate) (ins : LitSet) (gate : Nat) (C : List Lit) (cs : LitSet) : Bool :=
  match g.kind with
  | .and =>
    (cs.contains (gate, false) && C.any fun l => isInput g ins l) ||
      (cs.contains (gate, true) && g.inputs.all fun l => cs.contains (negLit l))
  | .or =>
    (cs.contains (gate, true) && C.any fun l => isInput g ins (negLit l)) ||
      (cs.contains (gate, false) && g.inputs.all fun l => cs.contains l)

/-- The clause `C` contains a clause of the gate with number `gate`, or the output literal if
`gate` is `0`. -/
def origOk (q : Qcir) (insets : Array LitSet) (gate : Nat) (C : List Lit) : Bool :=
  let cs := Std.HashSet.ofList C
  noTautB C cs &&
    if gate == 0 then cs.contains q.output
    else if gate ≤ q.numVars then false
    else
      match q.gates[gate - (q.numVars + 1)]? with
      | none => false
      | some g => gateOk g (insets.getD (gate - (q.numVars + 1)) ∅) gate C cs

theorem clause_eval_of_subset {τ : Assignment} {D C : List Lit}
    (hsub : ∀ l ∈ D, l ∈ C) (hD : CNF.Clause.eval τ D = true) :
    CNF.Clause.eval τ C = true := by
  obtain ⟨l, hl, hlτ⟩ := clause_eval_iff.mp hD
  exact clause_eval_iff.mpr ⟨l, hsub l hl, hlτ⟩

theorem mem_of_contains_ofList {C : List Lit} {l : Lit}
    (h : (Std.HashSet.ofList C).contains l = true) : l ∈ C := by
  simpa using h

theorem mem_of_isInput {g : Gate} {ins : LitSet} {l : Lit}
    (hins : g.inputs.length > wideGate → ins = Std.HashSet.ofList g.inputs)
    (h : isInput g ins l = true) : l ∈ g.inputs := by
  unfold isInput at h
  split at h
  · rename_i hw
    rw [hins hw] at h
    exact mem_of_contains_ofList h
  · simpa using h

/-- A clause accepted by `gateOk` contains a clause of the gate. -/
theorem gateOk_sound {g : Gate} {ins : LitSet} {gate : Nat} {C : List Lit}
    (hins : g.inputs.length > wideGate → ins = Std.HashSet.ofList g.inputs)
    (h : gateOk g ins gate C (Std.HashSet.ofList C) = true) :
    ∃ D ∈ g.clauses gate, ∀ l ∈ D, l ∈ C := by
  unfold gateOk at h
  unfold Gate.clauses
  cases hk : g.kind <;> simp only [hk, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  · rcases h with ⟨hg, hany⟩ | ⟨hg, hall⟩
    · obtain ⟨l, hl, hin⟩ := List.any_eq_true.mp hany
      refine ⟨[(gate, false), l], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨l, mem_of_isInput hins hin, rfl⟩), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mem_of_contains_ofList hg
      · obtain rfl : x = l := by simpa using hx
        exact hl
    · refine ⟨_, List.mem_cons_self, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mem_of_contains_ofList hg
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact mem_of_contains_ofList (List.all_eq_true.mp hall l hl)
  · rcases h with ⟨hg, hany⟩ | ⟨hg, hall⟩
    · obtain ⟨l, hl, hin⟩ := List.any_eq_true.mp hany
      refine ⟨[(gate, true), l], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨negLit l, mem_of_isInput hins hin, by rw [negLit_negLit]⟩), ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mem_of_contains_ofList hg
      · obtain rfl : x = l := by simpa using hx
        exact hl
    · refine ⟨_, List.mem_cons_self, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact mem_of_contains_ofList hg
      · exact mem_of_contains_ofList (List.all_eq_true.mp hall x hx)

theorem origOk_tseitin {q : Qcir} {gate : Nat} {C : List Lit}
    (h : origOk q (mkInsets q) gate C = true) :
    NoTautL C ∧ ∀ τ, CNF.eval τ q.tseitin = true → CNF.Clause.eval τ C = true := by
  simp only [origOk, Bool.and_eq_true] at h
  obtain ⟨hnt, h⟩ := h
  refine ⟨noTautL_of_noTautB hnt, fun τ hτ => ?_⟩
  have hT := cnf_eval_tseitin.mp hτ
  split at h
  · -- output
    have hout : CNF.Clause.eval τ ([q.output] : List Lit) = true := hT _ List.mem_cons_self
    refine clause_eval_of_subset (D := ([q.output] : List Lit)) ?_ hout
    intro l hl
    obtain rfl : l = q.output := by simpa using hl
    exact mem_of_contains_ofList h
  · split at h
    · cases h
    · rename_i hg0 hgn
      split at h
      · cases h
      · rename_i g hg
        have hins : g.inputs.length > wideGate →
            (mkInsets q).getD (gate - (q.numVars + 1)) ∅ = Std.HashSet.ofList g.inputs := by
          intro hw
          obtain ⟨hlt, hget⟩ := Array.getElem?_eq_some_iff.mp hg
          simp only [mkInsets, Array.getD, Array.size_map, hlt, dite_true, Array.getInternal_eq_getElem,
            Array.getElem_map, hget]
          rw [ite_eq_left hw]
        obtain ⟨D, hD, hsub⟩ := gateOk_sound hins h
        refine clause_eval_of_subset hsub (hT D (List.mem_cons_of_mem _ ?_))
        have hg' : q.gates.toList[gate - (q.numVars + 1)]? = some g := by
          rw [Array.getElem?_toList]; exact hg
        have hmem := mem_tseitinFrom (k := q.numVars + 1) hg' D
        have hnum : q.numVars + 1 + (gate - (q.numVars + 1)) = gate := by omega
        rw [hnum] at hmem
        exact hmem hD

/-- An original clause holds whenever the matrix is true, with the gates at their values. -/
theorem origOk_sound {q : Qcir} (hwf : q.wf = true) {gate : Nat} {C : List Lit}
    (h : origOk q (mkInsets q) gate C = true) :
    NoTautL C ∧ ∀ σ, q.matrix σ = true → CNF.Clause.eval (q.extend σ) C = true := by
  obtain ⟨hnt, hC⟩ := origOk_tseitin h
  exact ⟨hnt, fun σ hσ => hC _ (tseitin_eval (extend_consistent hwf σ) hσ)⟩

/-! ## The invariant -/

/-- If `q` is true, then so is the formula with a matrix `f` that implies the matrix of `q` and
all clauses in the database. -/
def Inv (c : Ctx) (db : Db) : Prop :=
  c.q.True →
    ∃ f : Assignment → Bool, evalPrefixF c.q.pre (fun _ => false) f ∧
      (∀ σ, f σ = true → c.q.matrix σ = true) ∧ DbOk c.q f db

theorem Inv.empty (c : Ctx) : Inv c ∅ :=
  fun h => ⟨c.q.matrix, h, fun _ h => h, fun id C hC => by simp at hC⟩

theorem Inv.addOrig {c : Ctx} (hc : c.Valid) {db : Db} (hinv : Inv c db) {gate : Nat}
    (id : Nat) {C : List Lit} (h : origOk c.q (mkInsets c.q) gate C = true) :
    Inv c (db.insert id C) := by
  intro hT
  obtain ⟨f, hf, himp, hdb⟩ := hinv hT
  obtain ⟨hnt, hC⟩ := origOk_sound hc.1 h
  exact ⟨f, hf, himp, hdb.insert hnt fun σ hσ => hC σ (himp σ hσ)⟩

theorem Inv.addDerived {c : Ctx} (hc : c.Valid) {db : Db} (hinv : Inv c db)
    (id : Nat) {C : List Lit} {ants : List Nat} (h : derive c db C ants = true) :
    Inv c (db.insert id C) := by
  intro hT
  obtain ⟨f, hf, himp, hdb⟩ := hinv hT
  obtain ⟨hnt, f', hf', himp', hC⟩ := derive_sound hc hf hdb h
  exact ⟨f', hf', fun σ hσ => himp σ (himp' σ hσ), (hdb.mono himp').insert hnt hC⟩

theorem Inv.delete {c : Ctx} {db : Db} (hinv : Inv c db) (ids : List Nat) :
    Inv c (ids.foldl (fun db id => db.erase id) db) := by
  intro hT
  obtain ⟨f, hf, himp, hdb⟩ := hinv hT
  exact ⟨f, hf, himp, DbOk.eraseMany ids hdb⟩

/-- If the empty clause can be derived, `q` is false. -/
theorem refuted_sound {c : Ctx} (hc : c.Valid) {db : Db} (hinv : Inv c db)
    {ants : List Nat} (h : derive c db ([] : List Lit) ants = true) : ¬ c.q.True := by
  intro hT
  obtain ⟨f, hf, _, hdb⟩ := hinv hT
  obtain ⟨_, f', hf', _, hC⟩ := derive_sound hc hf hdb h
  refine not_evalPrefixF_of_false (fun σ => ?_) _ _ hf'
  cases hσ : f' σ
  · rfl
  · have := hC σ hσ
    simp at this

end Qlrup
