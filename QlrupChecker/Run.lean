/-
# QlrupChecker.Run — checking a proof (proved)

`check q feed fuel` runs through the steps of a proof, delivered in blocks by `feed`, and
returns `some false` if the proof derives the empty clause, `some true` if it derives the empty
term, and `none` if the proof is rejected. The soundness theorems are

* `check_false_sound : check q feed fuel = some false → ¬ q.True`
* `check_true_sound : check q feed fuel = some true → q.True`

for every `feed`: nothing about the source of the steps is assumed.

Terms are handled by duality. A term of `q` is the negation of a clause of the dual formula
`q.dual` (quantifiers swapped, output negated), term resolution and existential reduction for
`q` are resolution and universal reduction for `q.dual`, and `q` is true iff `q.dual` is false
(`dual_true`). So the checker negates the literals of terms and checks them as clauses of
`q.dual`, in a database of their own.

The steps of lazy expansion (`doc/proof-format.md`, "Instantiation") change the formula: a copy
of a gate under the current assignment is a new gate (`QlrupChecker.AddGate`), so the state of
the checker contains the formula as it is now, which is true iff the given one is
(`StInv.iff`). The copies of variables are not supported; a proof with such a step is rejected.
-/
import QlrupChecker.Inst

namespace Qlrup

open Qbf Qcir

/-! ## The dual formula -/

/-- The negation of `q` in prenex form. -/
def Qcir.dual (q : Qcir) : Qcir :=
  { q with quants := q.quants.map Quant.dual, output := negLit q.output }

namespace Qcir

theorem dual_numVars (q : Qcir) : q.dual.numVars = q.numVars := by
  simp [dual, numVars]

theorem dual_wf (q : Qcir) : q.dual.wf = q.wf := by
  simp only [wf, dual, numVars, maxVar, negLit, Array.size_map]
  rfl

theorem dual_matrix (q : Qcir) (σ : Assignment) : q.dual.matrix σ = !q.matrix σ := by
  simp [matrix, extend, dual, numVars, litVal_negLit]

theorem prefixFrom_dual (k : Nat) (qs : List Quant) :
    prefixFrom k (qs.map Quant.dual) = Prefix.dual (prefixFrom k qs) := by
  induction qs generalizing k with
  | nil => rfl
  | cons qt qs ih => simp [prefixFrom, Prefix.dual, ih (k + 1)]

theorem dual_pre (q : Qcir) : q.dual.pre = Prefix.dual q.pre := by
  simp [pre, dual, prefixFrom_dual]

theorem evalPrefixF_dual (f : Assignment → Bool) :
    ∀ (p : Prefix) (σ : Assignment),
      evalPrefixF (Prefix.dual p) σ (fun τ => !f τ) ↔ ¬ evalPrefixF p σ f
  | [], σ => by simp [Prefix.dual, evalPrefixF]
  | (.ex, x) :: p, σ => by
      have ih := fun b => evalPrefixF_dual f p σ[x ↦ b]
      simp only [Prefix.dual, List.map_cons, Quant.dual, evalPrefixF, not_exists]
      exact forall_congr' ih
  | (.all, x) :: p, σ => by
      have ih := fun b => evalPrefixF_dual f p σ[x ↦ b]
      simp only [Prefix.dual, List.map_cons, Quant.dual, evalPrefixF, Classical.not_forall]
      exact exists_congr ih

/-- A formula is true iff its dual is false. -/
theorem dual_true (q : Qcir) : q.dual.True ↔ ¬ q.True := by
  have hm : q.dual.matrix = fun τ => !q.matrix τ := funext (dual_matrix q)
  unfold True
  rw [dual_pre, hm]
  exact evalPrefixF_dual _ _ _

end Qcir

/-! ## Proof steps -/

/-- A step of a proof (see `doc/proof-format.md`). -/
inductive Step where
  | orig (id : Nat) (term : Bool) (gate : Nat) (lits : List Lit)
  | derived (id : Nat) (term : Bool) (lits : List Lit) (ants : List Nat)
  | delete (ids : List Nat)
  /-- `e`: the current assignment. -/
  | assign (lits : List Lit)
  /-- `x`: a copy `v` of `base` under the current assignment. -/
  | ext (v base : Nat) (lits : List Lit)
  /-- `i`: the instance of `premise` under the current assignment. -/
  | inst (id : Nat) (term : Bool) (premise : Nat) (lits : List Lit)
  deriving Inhabited

/-- A formula with the masks of its gates, for the formula and for its dual. -/
structure Env where
  q : Qcir
  conesC : Cones
  conesT : Cones
  /-- The sets of inputs of wide gates (the formula and its dual have the same gates). -/
  insets : Array LitSet

/-- The formula, for clauses. -/
def Env.cC (e : Env) : Ctx := { q := e.q, cones := e.conesC }

/-- The dual formula, for (the negations of) terms. -/
def Env.cT (e : Env) : Ctx := { q := e.q.dual, cones := e.conesT }

def Env.ok (e : Env) : Bool :=
  e.q.wf && conesOk e.q e.conesC && conesOk e.q.dual e.conesT &&
    e.conesC.masks.size == e.q.gates.size && e.conesT.masks.size == e.q.gates.size

def mkEnv (q : Qcir) : Env :=
  { q, conesC := mkCones q, conesT := mkCones q.dual, insets := mkInsets q }

theorem mkInsets_dual (q : Qcir) : mkInsets q.dual = mkInsets q := rfl

/-- What the checks rely on. -/
structure Env.Good (e : Env) : Prop where
  wf : e.q.wf = true
  okC : conesOk e.q e.conesC = true
  okT : conesOk e.q.dual e.conesT = true
  szC : e.conesC.masks.size = e.q.gates.size
  szT : e.conesT.masks.size = e.q.gates.size
  ins : e.insets = mkInsets e.q

theorem Env.Good.wfT {e : Env} (h : e.Good) : e.q.dual.wf = true := by
  rw [dual_wf]; exact h.wf

theorem Env.Good.vC {e : Env} (h : e.Good) : e.cC.Valid := ⟨h.wf, h.okC⟩

theorem Env.Good.vT {e : Env} (h : e.Good) : e.cT.Valid := ⟨h.wfT, h.okT⟩

/-- The formula with one more gate, if the gate is over what there is. -/
def Env.addGate (e : Env) (g : Gate) : Option Env :=
  let m := gateMask e.q.numVars e.conesC.masks g
  if inputsOk e.q g && inputsOk e.q.dual g && newGateOk e.q e.conesC g m &&
      newGateOk e.q.dual e.conesT g m then
    some { q := e.q.addGate g, conesC := e.conesC.push m, conesT := e.conesT.push m,
           insets := e.insets.push
             (if g.inputs.length > wideGate then Std.HashSet.ofList g.inputs else ∅) }
  else none

theorem Env.addGate_spec {e e' : Env} {g : Gate} (hg : e.Good) (h : e.addGate g = some e') :
    e'.Good ∧ e'.q = e.q.addGate g := by
  unfold Env.addGate at h
  simp only at h
  split at h
  · rename_i hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨hin, hinT⟩, hnC⟩, hnT⟩ := hchk
    simp only [Option.some.injEq] at h
    subst h
    refine ⟨⟨addGate_wf hg.wf hin, conesOk_addGate hg.wf hg.szC hg.okC hin hnC, ?_, ?_, ?_, ?_⟩, rfl⟩
    · exact conesOk_addGate (q := e.q.dual) hg.wfT hg.szT hg.okT hinT hnT
    · simp only [Cones.push, Array.size_push, Qcir.addGate, hg.szC]
    · simp only [Cones.push, Array.size_push, Qcir.addGate, hg.szT]
    · show _ = mkInsets (e.q.addGate g)
      rw [mkInsets_addGate, hg.ins]
  · cases h

/-- Adds `k` gates without inputs, so that the next gate gets the number wanted. -/
def padEnv : Nat → Env → Option Env
  | 0, e => some e
  | k + 1, e =>
    match e.addGate { kind := .and, inputs := [] } with
    | none => none
    | some e' => padEnv k e'

/-- The clauses, and the negations of the terms, that have been added; the formula with the
copies made so far; the current assignment, the images of the first gates under it, how many
of them are up to date, and the gates by what they are. -/
structure State where
  env : Env
  clauses : Db := ∅
  terms : Db := ∅
  alpha : Alpha := ∅
  imgs : Array Img := #[]
  front : Nat := 0
  tab : DefTab := ∅

inductive Outcome where
  | more (st : State)
  | done (result : Bool)
  | fail

def eraseMany (db : Db) (ids : List Nat) : Db := ids.foldl (fun db id => db.erase id) db

/-- No proof step asks for more gates without inputs than this at once. -/
def padLimit : Nat := 1 <<< 28

/-- The step `x v base`: the gate `base` under the current assignment is a gate of several
inputs, which becomes the gate `v`. -/
def stepExt (st : State) (v base : Nat) : Outcome :=
  let q := st.env.q
  if decide (q.numVars < base) && decide (base ≤ q.maxVar) && decide (q.maxVar < v) &&
      decide (v ≤ q.maxVar + padLimit) then
    match padEnv (v - q.maxVar - 1) st.env with
    | none => .fail
    | some e1 =>
      let idx := base - (e1.q.numVars + 1)
      let imgs := fillImgs e1.q st.tab st.alpha (idx - st.front) st.front st.imgs
      match e1.q.gates[idx]? with
      | none => .fail
      | some gb =>
        match foldImgs (gb.kind == GateKind.or) (gb.inputs.map (imgLit e1.q st.alpha imgs)) with
        | .defn c =>
          if v == e1.q.maxVar + 1 then
            match e1.addGate { kind := gb.kind, inputs := c } with
            | none => .fail
            | some e2 =>
              .more { st with env := e2, imgs := setImg imgs idx (.lit (v, true)),
                              front := idx + 1,
                              tab := st.tab.insert (gb.kind == GateKind.or, c) v }
          else .fail
        | _ => .fail
  else .fail

/-- The images of all gates under the current assignment. -/
def State.fill (st : State) : State :=
  { st with imgs := fillImgs st.env.q st.tab st.alpha (st.env.q.gates.size - st.front) st.front
              st.imgs,
            front := st.env.q.gates.size }

def step (st : State) : Step → Outcome
  | .orig id term gate lits =>
    let e := st.env
    if st.clauses.contains id || st.terms.contains id || !inRange e.q.maxVar lits then .fail
    else if term then
      let C := lits.map negLit
      if origOk e.q.dual e.insets gate C then .more { st with terms := st.terms.insert id C } else .fail
    else
      if origOk e.q e.insets gate lits then .more { st with clauses := st.clauses.insert id lits }
      else .fail
  | .derived id term lits ants =>
    let e := st.env
    if st.clauses.contains id || st.terms.contains id || !inRange e.q.maxVar lits then .fail
    else if term then
      if derive e.cT st.terms (lits.map negLit) ants then
        if lits.isEmpty then .done true
        else .more { st with terms := st.terms.insert id (lits.map negLit) }
      else .fail
    else
      if derive e.cC st.clauses lits ants then
        if lits.isEmpty then .done false
        else .more { st with clauses := st.clauses.insert id lits }
      else .fail
  | .delete ids =>
    .more { st with clauses := eraseMany st.clauses ids, terms := eraseMany st.terms ids }
  | .assign lits =>
    let α : Alpha := lits.foldl (fun m l => m.insert l.1 l.2) ∅
    if alphaOk st.env.q α then .more { st with alpha := α, imgs := #[], front := 0 } else .fail
  | .ext v base _ => stepExt st v base
  | .inst id term premise lits =>
    let st := st.fill
    let e := st.env
    if st.clauses.contains id || st.terms.contains id || !inRange e.q.maxVar lits then .fail
    else if term then
      if instOk e.cT st.terms st.alpha st.imgs (lits.map negLit) premise then
        if lits.isEmpty then .done true
        else .more { st with terms := st.terms.insert id (lits.map negLit) }
      else .fail
    else
      if instOk e.cC st.clauses st.alpha st.imgs lits premise then
        if lits.isEmpty then .done false
        else .more { st with clauses := st.clauses.insert id lits }
      else .fail

def runBlock : State → List Step → Outcome
  | st, [] => .more st
  | st, s :: ss =>
    match step st s with
    | .more st' => runBlock st' ss
    | .done r => .done r
    | .fail => .fail

/-- Checks the blocks `feed i`, `feed (i + 1)`, ... until an empty constraint is derived. -/
def run (feed : Nat → Option (Array Step)) : State → Nat → Nat → Option Bool
  | _, 0, _ => none
  | st, fuel + 1, i =>
    match feed i with
    | none => none
    | some block =>
      match runBlock st block.toList with
      | .more st' => run feed st' fuel (i + 1)
      | .done r => some r
      | .fail => none

/-- Checks a proof for `q`: `some false` if it shows that `q` is false, `some true` if it shows
that `q` is true, and `none` if it is rejected. -/
def check (q : Qcir) (feed : Nat → Option (Array Step)) (fuel : Nat) : Option Bool :=
  let e := mkEnv q
  if e.ok then run feed { env := e } fuel 0 else none

/-! ## Soundness -/

namespace Qcir

theorem dual_maxVar (q : Qcir) : q.dual.maxVar = q.maxVar := by
  simp [maxVar, dual, numVars]

theorem dual_extend (q : Qcir) (σ : Assignment) : q.dual.extend σ = q.extend σ := by
  simp [extend, dual, numVars]

end Qcir

theorem AlphaOk.dual {q : Qcir} {α : Alpha} (h : AlphaOk q α) : AlphaOk q.dual α :=
  fun v b hv => by rw [dual_numVars]; exact h v b hv

theorem ImgsOk.dual {q : Qcir} {α : Alpha} {imgs : Array Img} (h : ImgsOk q α imgs) :
    ImgsOk q.dual α imgs := by
  refine ⟨h.1, fun i im hi => ?_⟩
  rcases h.2 i im hi with hu | ⟨hb, hval⟩
  · exact Or.inl hu
  · refine Or.inr ⟨by rw [dual_maxVar]; exact hb, fun σ hσ => ?_⟩
    rw [dual_extend, dual_numVars]
    exact hval σ hσ

/-- The invariant of the checker, for a proof about `q₀`. -/
structure StInv (q₀ : Qcir) (st : State) : Prop where
  good : st.env.Good
  iff : st.env.q.True ↔ q₀.True
  invC : Inv st.env.cC st.clauses
  invT : Inv st.env.cT st.terms
  rngC : DbRange st.env.q.maxVar st.clauses
  rngT : DbRange st.env.q.maxVar st.terms
  alpha : AlphaOk st.env.q st.alpha
  imgs : ImgsOk st.env.q st.alpha st.imgs

/-- What a result means. -/
def Meaning (q : Qcir) (r : Bool) : Prop := if r then q.True else ¬ q.True

theorem inRange_negLit {n : Nat} {lits : List Lit} (h : inRange n lits = true) :
    ∀ l ∈ lits.map negLit, l.1 ≤ n := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact inRange_spec h l' hl'

/-- The invariant with one more gate. -/
theorem StInv.addGate {q₀ : Qcir} {st : State} (h : StInv q₀ st) {g : Gate} {e' : Env}
    (he : st.env.addGate g = some e') : StInv q₀ { st with env := e' } := by
  obtain ⟨hgood, hq⟩ := Env.addGate_spec h.good he
  have hmax : e'.q.maxVar = st.env.q.maxVar + 1 := by rw [hq]; exact addGate_maxVar _ _
  refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show e'.q.True ↔ q₀.True
    rw [hq]; exact (addGate_true g h.good.wf).trans h.iff
  · show Inv { q := e'.q, cones := e'.conesC } st.clauses
    rw [hq]; exact Inv.addGate g h.good.wf h.invC h.rngC
  · show Inv { q := e'.q.dual, cones := e'.conesT } st.terms
    rw [hq]
    exact Inv.addGate (q := st.env.q.dual) g h.good.wfT h.invT
      (by rw [dual_maxVar]; exact h.rngT)
  · show DbRange e'.q.maxVar st.clauses
    exact h.rngC.mono (by omega)
  · show DbRange e'.q.maxVar st.terms
    exact h.rngT.mono (by omega)
  · show AlphaOk e'.q st.alpha
    rw [hq]; exact h.alpha
  · show ImgsOk e'.q st.alpha st.imgs
    rw [hq]; exact h.imgs.addGate g

theorem StInv.pad {q₀ : Qcir} :
    ∀ (k : Nat) {st : State} {e' : Env}, StInv q₀ st → padEnv k st.env = some e' →
      StInv q₀ { st with env := e' }
  | 0, st, e', h, he => by
      simp only [padEnv, Option.some.injEq] at he
      subst he; exact h
  | k + 1, st, e', h, he => by
      simp only [padEnv] at he
      split at he
      · cases he
      · rename_i e1 he1
        exact StInv.pad k (st := { st with env := e1 }) (h.addGate he1) he

theorem stepExt_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) (v base : Nat) :
    (∀ st', stepExt st v base = .more st' → StInv q₀ st') ∧
      (∀ r, stepExt st v base = .done r → Meaning q₀ r) := by
  refine ⟨fun st' h => ?_, fun r h => ?_⟩
  · unfold stepExt at h
    simp only at h
    split at h
    · rename_i hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      obtain ⟨⟨⟨hb1, hb2⟩, _⟩, _⟩ := hchk
      split at h
      · cases h
      · rename_i e1 he1
        have h1 := StInv.pad _ hinv he1
        split at h
        · cases h
        · rename_i gb hgb
          have hfill : ImgsOk e1.q st.alpha
              (fillImgs e1.q st.tab st.alpha (base - (e1.q.numVars + 1) - st.front) st.front
                st.imgs) :=
            fillImgs_ok h1.good.wf st.tab _ _ h1.imgs
          split at h
          · rename_i c hfold
            split at h
            · rename_i hv
              have hv' : v = e1.q.maxVar + 1 := by simpa using hv
              split at h
              · cases h
              · rename_i e2 he2
                cases h
                obtain ⟨_, hq2⟩ := Env.addGate_spec h1.good he2
                have h2 := StInv.addGate (st := { st with env := e1 }) h1 he2
                have hidx : base - (e1.q.numVars + 1) < e1.q.gates.size :=
                  (Array.getElem?_eq_some_iff.mp hgb).1
                have hbase : e1.q.numVars + 1 + (base - (e1.q.numVars + 1)) ≤ e1.q.maxVar := by
                  simp only [maxVar]; omega
                refine { h2 with imgs := ?_ }
                show ImgsOk e2.q st.alpha _
                rw [hq2]
                refine (hfill.addGate _).setImg
                  (by simp only [Qcir.addGate, Array.size_push]; omega) ?_
                refine Or.inr ⟨?_, fun σ hσ => ?_⟩
                · show decide (v ≤ (e1.q.addGate _).maxVar) = true
                  rw [addGate_maxVar, hv']
                  simp
                · simp only [addGate_numVars]
                  rw [addGate_extend_ne _ _ σ (by omega)]
                  have := fold_gate h1.good.wf hfill hgb hσ
                  rw [hfold] at this
                  simp only [FoldRes.Means] at this
                  rw [this]
                  show _ = ((e1.q.addGate _).extend σ v == true)
                  rw [hv', addGate_extend_new]
                  unfold Gate.eval
                  cases hk : gb.kind <;> simp
            · cases h
          all_goals cases h
    · cases h
  · unfold stepExt at h
    simp only at h
    repeat (first | cases h | split at h)

theorem State.fill_inv {q₀ : Qcir} {st : State} (h : StInv q₀ st) : StInv q₀ st.fill :=
  { h with imgs := fillImgs_ok h.good.wf st.tab _ _ h.imgs }

theorem step_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) (s : Step) :
    (∀ st', step st s = .more st' → StInv q₀ st') ∧
      (∀ r, step st s = .done r → Meaning q₀ r) := by
  have hvC : st.env.cC.Valid := hinv.good.vC
  have hvT : st.env.cT.Valid := hinv.good.vT
  cases s with
  | orig id term gate lits =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        split at h
        · cases h
        · rename_i hpre
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true',
            Bool.not_eq_false] at hpre
          have hr := hpre.2
          split at h
          · split at h
            · rename_i hok; cases h
              exact { hinv with
                invT := hinv.invT.addOrig hvT id (by
                  show origOk st.env.q.dual (mkInsets st.env.q.dual) _ _ = true
                  rw [mkInsets_dual, ← hinv.good.ins]; exact hok)
                rngT := hinv.rngT.insert (inRange_negLit hr) }
            · cases h
          · split at h
            · rename_i hok; cases h
              exact { hinv with
                invC := hinv.invC.addOrig hvC id (by
                  show origOk st.env.q (mkInsets st.env.q) _ _ = true
                  rw [← hinv.good.ins]; exact hok)
                rngC := hinv.rngC.insert (inRange_spec hr) }
            · cases h
      · simp only [step] at h
        repeat (first | cases h | split at h)
  | derived id term lits ants =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        split at h
        · cases h
        · rename_i hpre
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true',
            Bool.not_eq_false] at hpre
          have hr := hpre.2
          split at h
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hinv with
                  invT := hinv.invT.addDerived hvT id hok
                  rngT := hinv.rngT.insert (inRange_negLit hr) }
            · cases h
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hinv with
                  invC := hinv.invC.addDerived hvC id hok
                  rngC := hinv.rngC.insert (inRange_spec hr) }
            · cases h
      · simp only [step] at h
        split at h
        · cases h
        · split at h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                have hf : ¬ st.env.q.dual.True := refuted_sound hvT hinv.invT hok
                simp only [Meaning, ite_true]
                exact hinv.iff.mp (Classical.not_not.mp fun hn => hf ((dual_true _).mpr hn))
              · cases h
            · cases h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                have hf : ¬ st.env.q.True := refuted_sound hvC hinv.invC hok
                simp only [Meaning]
                exact fun hT => hf (hinv.iff.mpr hT)
              · cases h
            · cases h
  | delete ids =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        cases h
        exact { hinv with
          invC := hinv.invC.delete ids, invT := hinv.invT.delete ids
          rngC := DbRange.eraseMany ids hinv.rngC, rngT := DbRange.eraseMany ids hinv.rngT }
      · simp only [step] at h
        cases h
  | assign lits =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        split at h
        · rename_i hok
          cases h
          exact { hinv with alpha := alphaOk_spec hok, imgs := ImgsOk.empty _ _ }
        · cases h
      · simp only [step] at h
        split at h <;> cases h
  | ext v base lits => exact stepExt_sound hinv v base
  | inst id term premise lits =>
      have hfill := State.fill_inv hinv
      have hvC' : st.fill.env.cC.Valid := hfill.good.vC
      have hvT' : st.fill.env.cT.Valid := hfill.good.vT
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        split at h
        · cases h
        · rename_i hpre
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true',
            Bool.not_eq_false] at hpre
          have hr := hpre.2
          split at h
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hfill with
                  invT := hfill.invT.addInst hvT' hfill.alpha.dual hfill.imgs.dual id hok
                  rngT := hfill.rngT.insert (inRange_negLit hr) }
            · cases h
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hfill with
                  invC := hfill.invC.addInst hvC' hfill.alpha hfill.imgs id hok
                  rngC := hfill.rngC.insert (inRange_spec hr) }
            · cases h
      · simp only [step] at h
        split at h
        · cases h
        · split at h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                have hf : ¬ st.fill.env.q.dual.True :=
                  refuted_inst hvT' hfill.invT hfill.alpha.dual hfill.imgs.dual hok
                simp only [Meaning, ite_true]
                exact hfill.iff.mp (Classical.not_not.mp fun hn => hf ((dual_true _).mpr hn))
              · cases h
            · cases h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                have hf : ¬ st.fill.env.q.True :=
                  refuted_inst hvC' hfill.invC hfill.alpha hfill.imgs hok
                simp only [Meaning]
                exact fun hT => hf (hfill.iff.mpr hT)
              · cases h
            · cases h

theorem runBlock_sound {q₀ : Qcir} :
    ∀ (ss : List Step) {st : State}, StInv q₀ st →
      (∀ st', runBlock st ss = .more st' → StInv q₀ st') ∧
        (∀ r, runBlock st ss = .done r → Meaning q₀ r)
  | [], st, hinv => by
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [runBlock] at h; cases h; exact hinv
      · simp only [runBlock] at h; cases h
  | s :: ss, st, hinv => by
      obtain ⟨hmore, hdone⟩ := step_sound hinv s
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [runBlock] at h
        split at h
        · rename_i st₁ hst
          exact (runBlock_sound ss (hmore st₁ hst)).1 st' h
        · cases h
        · cases h
      · simp only [runBlock] at h
        split at h
        · rename_i st₁ hst
          exact (runBlock_sound ss (hmore st₁ hst)).2 r h
        · rename_i r' hst
          cases h
          exact hdone r hst
        · cases h

theorem run_sound {q₀ : Qcir} (feed : Nat → Option (Array Step)) :
    ∀ (fuel : Nat) (st : State) (i : Nat) {r : Bool}, StInv q₀ st →
      run feed st fuel i = some r → Meaning q₀ r
  | 0, _, _, _, _, h => by simp [run] at h
  | fuel + 1, st, i, r, hinv, h => by
      simp only [run] at h
      split at h
      · cases h
      · rename_i block _
        obtain ⟨hmore, hdone⟩ := runBlock_sound block.toList hinv
        split at h
        · rename_i st' hst
          exact run_sound feed fuel st' (i + 1) (hmore st' hst) h
        · rename_i r' hst
          cases h
          exact hdone r hst
        · cases h

theorem check_sound {q : Qcir} {feed : Nat → Option (Array Step)} {fuel : Nat} {r : Bool}
    (h : check q feed fuel = some r) : Meaning q r := by
  simp only [check] at h
  split at h
  · rename_i he
    simp only [Env.ok, Bool.and_eq_true, beq_iff_eq] at he
    obtain ⟨⟨⟨⟨hwf, hC⟩, hT⟩, hsC⟩, hsT⟩ := he
    refine run_sound feed fuel { env := mkEnv q } 0 ?_ h
    exact {
      good := ⟨hwf, hC, hT, hsC, hsT, rfl⟩
      iff := Iff.rfl
      invC := Inv.empty _
      invT := Inv.empty _
      rngC := DbRange.empty _
      rngT := DbRange.empty _
      alpha := fun v b hv => by simp at hv
      imgs := ImgsOk.empty _ _ }
  · cases h

/-- A proof that derives the empty clause shows that the formula is false. -/
theorem check_false_sound {q : Qcir} {feed : Nat → Option (Array Step)} {fuel : Nat}
    (h : check q feed fuel = some false) : ¬ q.True := by
  simpa [Meaning] using check_sound h

/-- A proof that derives the empty term shows that the formula is true. -/
theorem check_true_sound {q : Qcir} {feed : Nat → Option (Array Step)} {fuel : Nat}
    (h : check q feed fuel = some true) : q.True := by
  simpa [Meaning] using check_sound h

/-! ## Reflection

The statements used by the `qlrup_true` and `qlrup_false` commands, with a Boolean hypothesis
that can be discharged by evaluating the checker. -/

/-- More blocks than any proof has. -/
def streamFuel : Nat := 1 <<< 40

theorem true_of_check (q : Qcir) (feed : Nat → Option (Array Step)) (fuel : Nat)
    (h : (check q feed fuel == some true) = true) : q.True :=
  check_true_sound (by simpa using h)

theorem false_of_check (q : Qcir) (feed : Nat → Option (Array Step)) (fuel : Nat)
    (h : (check q feed fuel == some false) = true) : ¬ q.True :=
  check_false_sound (by simpa using h)

end Qlrup
