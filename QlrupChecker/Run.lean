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
the checker contains the formula as it is now. A copy of a variable under an assignment of all
universal variables before it is a constant of the strategy (`QlrupChecker.Copy`); the checker
has a gate without inputs for it, and the invariant is about a formula with the right constants
in these places (`QlrupChecker.Ghost`, `InvW`).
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

/-- The clauses, and the negations of the terms, that have been added; the formula with the
copies made so far; the current assignment, whether it is one for terms, the variables that
may have another image than themselves, and the images computed under it; the gates by what
they are; the copies of variables, for clauses and for terms, and their indices as gates. -/
structure State where
  env : Env
  clauses : Db := ∅
  terms : Db := ∅
  alpha : Alpha := ∅
  term : Bool := false
  amask : Nat := 0
  memo : Memo := ⟨#[], #[]⟩
  tab : DefTab := ∅
  tabC : CopyTab := ∅
  tabT : CopyTab := ∅
  copies : Std.HashSet Nat := ∅

inductive Outcome where
  | more (st : State)
  | done (result : Bool)
  | fail

def eraseMany (db : Db) (ids : List Nat) : Db := ids.foldl (fun db id => db.erase id) db

/-- No proof step asks for more gates without inputs than this at once. -/
def padLimit : Nat := 1 <<< 28

/-- More steps than computing images ever takes. -/
def visitFuel : Nat := 1 <<< 48

/-- The copies of variables of the current kind of assignment. -/
def State.ctab (st : State) : CopyTab := if st.term then st.tabT else st.tabC

/-- One more gate, whose image is not known. -/
def State.addGate (st : State) (g : Gate) : Option State :=
  match st.env.addGate g with
  | none => none
  | some e => some { st with env := e, memo := { st.memo with imgs := st.memo.imgs.push .unknown } }

/-- Adds `k` gates without inputs, so that the next gate gets the number wanted. -/
def padState : Nat → State → Option State
  | 0, st => some st
  | k + 1, st =>
    match st.addGate { kind := .and, inputs := [] } with
    | none => none
    | some st' => padState k st'

/-- Computes the images of the literals. -/
def State.visit (st : State) (ls : List Lit) : State :=
  let q := st.env.q
  let stack := ls.filterMap fun l =>
    if q.numVars < l.1 then some (l.1 - (q.numVars + 1)) else none
  let m := Qlrup.visit q st.env.conesC st.amask st.tab st.ctab st.alpha visitFuel stack st.memo
  { st with memo := { m with vimgs := ensureVars q st.ctab st.alpha ls m.vimgs } }

/-- The step `x v base` for a gate `base`: under the current assignment it is a gate of
several inputs, which becomes the gate `v`. -/
def stepGate (st : State) (v base : Nat) : Outcome :=
  let q := st.env.q
  let idx := base - (q.numVars + 1)
  if st.copies.contains idx then .fail
  else
    match q.gates[idx]? with
    | none => .fail
    | some gb =>
      let st2 := st.visit gb.inputs
      let m := st2.memo
      match foldImgs (gb.kind == GateKind.or) (gb.inputs.map (imgLit q st.alpha m.vimgs m.imgs)) with
      | .defn c =>
        match st.env.addGate { kind := gb.kind, inputs := c } with
        | none => .fail
        | some e2 =>
          .more { st with env := e2,
                          memo := { vimgs := m.vimgs,
                                    imgs := setImg (m.imgs.push .unknown) idx (.lit (v, true)) },
                          tab := st.tab.insert (gb.kind == GateKind.or, c) v }
      | _ => .fail

/-- The step `x v y` for a variable `y`: every variable before `y` that the other player sets
is assigned, and `v` is a new gate without inputs. -/
def copyOk (st : State) (y : Nat) : Bool :=
  st.env.q.quants[y - 1]? == some (if st.term then Quant.all else Quant.ex) &&
    (List.range (y - 1)).all (fun i =>
      st.env.q.quants[i]? != some (if st.term then Quant.ex else Quant.all) ||
        st.alpha.contains (i + 1))

def stepCopy (st : State) (v y : Nat) : Outcome :=
  if copyOk st y then
    match st.env.addGate { kind := .and, inputs := [] } with
    | none => .fail
    | some e2 =>
      .more { st with env := e2,
                      memo := { vimgs := setImg st.memo.vimgs y (.lit (v, true)),
                                imgs := st.memo.imgs.push .unknown },
                      tabC := if st.term then st.tabC else st.tabC.insert (y, restr st.alpha y) v,
                      tabT := if st.term then st.tabT.insert (y, restr st.alpha y) v else st.tabT,
                      copies := st.copies.insert st.env.q.gates.size }
  else .fail

def stepExt (st : State) (v base : Nat) : Outcome :=
  let q := st.env.q
  if decide (q.maxVar < v) && decide (v ≤ q.maxVar + padLimit) && decide (1 ≤ base) &&
      decide (base ≤ q.maxVar) then
    match padState (v - q.maxVar - 1) st with
    | none => .fail
    | some st1 =>
      if v == st1.env.q.maxVar + 1 then
        if base ≤ st1.env.q.numVars then stepCopy st1 v base else stepGate st1 v base
      else .fail
  else .fail

/-- The variables that may have another image than themselves: the assigned ones, and the
variables of the other quantifier after the first of them. -/
def mkAmask (q : Qcir) (lits : List Lit) (term : Bool) : Nat :=
  let m := lits.foldl (fun m l => m ||| (1 <<< l.1)) 0
  let first := lits.foldl (fun k l => min k l.1) (q.numVars + 1)
  let own : Quant := if term then .all else .ex
  (List.range q.numVars).foldl
    (fun m i => if first < i + 1 && q.quants[i]? == some own then m ||| (1 <<< (i + 1)) else m) m

def stepInst (st : State) (id : Nat) (term : Bool) (premise : Nat) (lits : List Lit) : Outcome :=
  let e := st.env
  if st.clauses.contains id || st.terms.contains id || !inRange e.q.maxVar lits ||
      (term != st.term) then .fail
  else
    match (if term then st.terms else st.clauses)[premise]? with
    | none => .fail
    | some K =>
      let st := st.visit K
      if term then
        if instOk e.cT st.terms st.alpha st.memo.vimgs st.memo.imgs (lits.map negLit) premise then
          if lits.isEmpty then .done true
          else .more { st with terms := st.terms.insert id (lits.map negLit) }
        else .fail
      else
        if instOk e.cC st.clauses st.alpha st.memo.vimgs st.memo.imgs lits premise then
          if lits.isEmpty then .done false
          else .more { st with clauses := st.clauses.insert id lits }
        else .fail

def step (st : State) : Step → Outcome
  | .orig id term gate lits =>
    let e := st.env
    if st.clauses.contains id || st.terms.contains id || !inRange e.q.maxVar lits ||
        st.copies.contains (gate - (e.q.numVars + 1)) then .fail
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
    let q := st.env.q
    let α : Alpha := lits.foldl (fun m l => m.insert l.1 l.2) ∅
    let term := match lits with
      | [] => false
      | l :: _ => q.quants[l.1 - 1]? == some Quant.ex
    if alphaOk q α then
      .more { st with alpha := α, term := term, amask := mkAmask q lits term,
                      memo := { vimgs := Array.replicate (q.numVars + 1) .unknown,
                                imgs := Array.replicate q.gates.size .unknown } }
    else .fail
  | .ext v base _ => stepExt st v base
  | .inst id term premise lits => stepInst st id term premise lits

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

end Qcir

theorem Sim.undual {q q' : Qcir} {S : Nat → Prop} (h : Sim q.dual q' S) : Sim q q' S :=
  ⟨by rw [h.nv, dual_numVars], h.size, h.same, h.copy, h.copy'⟩

/-- The copies in the table are gates there are. -/
def TabRange (n : Nat) (t : CopyTab) : Prop :=
  ∀ (k : Nat × List Lit) (d : Nat), t[k]? = some d → d ≤ n

theorem RCopy.addGate {q : Qcir} {t : CopyTab} (g : Gate) (ht : TabRange q.maxVar t)
    {σ : Assignment} (h : RCopy q t σ) : RCopy (q.addGate g) t σ := by
  intro y νl d hd hh
  rw [addGate_extend_ne q g σ (by have := ht _ d hd; omega)]
  exact h y νl d hd hh

/-- The invariant for clauses (`P` is "the formula is true") and for the negations of terms
(`P` is "the dual formula is true"): if `P`, then there are a ghost `q'` of the formula `c.q`
of the checker and a matrix `f` such that the formula with matrix `f` is true, and `f` implies
the matrix of `q'`, the clauses of the database, what the table says of the copies of
variables and, if the current assignment is of this kind, that the images are right. -/
def InvW (P : Prop) (c : Ctx) (S : Nat → Prop) (db : Db) (ctab : CopyTab) (α : Alpha)
    (active : Bool) (m : Memo) : Prop :=
  P → ∃ q', Ghost c.q q' S ∧ ∃ f : Assignment → Bool,
    evalPrefixF q'.pre (fun _ => false) f ∧ (∀ σ, f σ = true → q'.matrix σ = true) ∧
    DbOk q' f db ∧ (∀ σ, f σ = true → RCopy q' ctab σ) ∧
    (active = true → m.Ok q' α (fun σ => f σ = true))

namespace InvW

variable {P : Prop} {c : Ctx} {S : Nat → Prop} {db : Db} {ctab : CopyTab} {α : Alpha}
  {a : Bool} {m : Memo}

/-- What a step has to show for a new clause `C`. -/
def StepOk (c : Ctx) (S : Nat → Prop) (db : Db) (ctab : CopyTab) (α : Alpha) (a : Bool)
    (m : Memo) (C : List Lit) : Prop :=
  ∀ (q' : Qcir) (f : Assignment → Bool), Ghost c.q q' S →
    evalPrefixF q'.pre (fun _ => false) f → (∀ σ, f σ = true → q'.matrix σ = true) →
    DbOk q' f db → (∀ σ, f σ = true → RCopy q' ctab σ) →
    (a = true → m.Ok q' α (fun σ => f σ = true)) →
    NoTautL C ∧ ∃ f' : Assignment → Bool, evalPrefixF q'.pre (fun _ => false) f' ∧
      (∀ σ, f' σ = true → f σ = true) ∧
      ∀ σ, f' σ = true → CNF.Clause.eval (q'.extend σ) C = true

theorem insert (h : InvW P c S db ctab α a m) (id : Nat) {C : List Lit}
    (hstep : StepOk c S db ctab α a m C) : InvW P c S (db.insert id C) ctab α a m := by
  intro hP
  obtain ⟨q', hg, f, hf, hm, hdb, hr, hmemo⟩ := h hP
  obtain ⟨hnt, f', hf', himp, hC⟩ := hstep q' f hg hf hm hdb hr hmemo
  exact ⟨q', hg, f', hf', fun σ hσ => hm σ (himp σ hσ), (hdb.mono himp).insert hnt hC,
    fun σ hσ => hr σ (himp σ hσ), fun ha => (hmemo ha).mono himp⟩

theorem refute (h : InvW P c S db ctab α a m) (hstep : StepOk c S db ctab α a m []) : ¬ P := by
  intro hP
  obtain ⟨q', hg, f, hf, hm, hdb, hr, hmemo⟩ := h hP
  obtain ⟨_, f', hf', _, hC⟩ := hstep q' f hg hf hm hdb hr hmemo
  refine not_evalPrefixF_of_false (fun σ => ?_) _ _ hf'
  cases hσ : f' σ
  · rfl
  · have := hC σ hσ
    simp at this

theorem erase (h : InvW P c S db ctab α a m) (ids : List Nat) :
    InvW P c S (ids.foldl (fun db id => db.erase id) db) ctab α a m := by
  intro hP
  obtain ⟨q', hg, f, hf, hm, hdb, hr, hmemo⟩ := h hP
  exact ⟨q', hg, f, hf, hm, DbOk.eraseMany ids hdb, hr, hmemo⟩

/-- Other images, or another assignment. -/
theorem setMemo (h : InvW P c S db ctab α a m) {α' : Alpha} {a' : Bool} {m' : Memo}
    (hm' : ∀ (q' : Qcir) (f : Assignment → Bool), Ghost c.q q' S →
      (∀ σ, f σ = true → RCopy q' ctab σ) → (a = true → m.Ok q' α (fun σ => f σ = true)) →
      a' = true → m'.Ok q' α' (fun σ => f σ = true)) :
    InvW P c S db ctab α' a' m' := by
  intro hP
  obtain ⟨q', hg, f, hf, hm, hdb, hr, hmemo⟩ := h hP
  exact ⟨q', hg, f, hf, hm, hdb, hr, hm' q' f hg hr hmemo⟩

/-- One more gate, the same in the ghost. -/
theorem addGate (h : InvW P c S db ctab α a m) (hwf : c.q.wf = true)
    (hrange : DbRange c.q.maxVar db) (htr : TabRange c.q.maxVar ctab) (g : Gate)
    {S' : Nat → Prop} {cones' : Cones} {m' : Memo}
    (hG : ∀ q', Ghost c.q q' S → Ghost (c.q.addGate g) (q'.addGate g) S')
    (hm' : ∀ (q' : Qcir) (f : Assignment → Bool), Ghost c.q q' S → q'.wf = true →
      (∀ σ, f σ = true → RCopy q' ctab σ) → (a = true → m.Ok q' α (fun σ => f σ = true)) →
      a = true → m'.Ok (q'.addGate g) α (fun σ => f σ = true)) :
    InvW P { q := c.q.addGate g, cones := cones' } S' db ctab α a m' := by
  intro hP
  obtain ⟨q', hg, f, hf, hm, hdb, hr, hmemo⟩ := h hP
  have hwf' := hg.wf hwf
  have hmax := hg.toSim.maxVar
  refine ⟨q'.addGate g, hG q' hg, f, hf, fun σ hσ => ?_, fun id C hC => ⟨(hdb id C hC).1,
    fun σ hσ => ?_⟩, fun σ hσ => (hr σ hσ).addGate g (by rw [hmax]; exact htr),
    hm' q' f hg hwf' hr hmemo⟩
  · rw [addGate_matrix g hwf']; exact hm σ hσ
  · rw [addGate_clause_eval q' g σ (by rw [hmax]; exact hrange id C hC)]
    exact (hdb id C hC).2 σ hσ

/-- A copy of the existential variable `y` under `νl`, which assigns every universal variable
before `y` and holds whenever the current assignment does. -/
theorem copyVar (h : InvW P c S db ctab α a m) (hwf : c.q.wf = true)
    (hrange : DbRange c.q.maxVar db) (htr : TabRange c.q.maxVar ctab) {y v : Nat}
    {νl : List Lit} {cones' : Cones} (hy1 : 1 ≤ y) (hyn : y ≤ c.q.numVars)
    (hy : c.q.quants[y - 1]? = some Quant.ex)
    (hcov : ∀ u, 1 ≤ u → u < y → c.q.quants[u - 1]? = some Quant.all → ∃ b, (u, b) ∈ νl)
    (hν : ∀ σ, Holds α σ → holdsB νl σ = true) (hv : v = c.q.maxVar + 1) :
    InvW P { q := c.q.addGate { kind := .and, inputs := [] }, cones := cones' }
      (fun i => S i ∨ i = c.q.gates.size) db (ctab.insert (y, νl) v) α a
      { vimgs := setImg m.vimgs y (.lit (v, true)), imgs := m.imgs.push .unknown } := by
  intro hP
  obtain ⟨q', hg, f, hf, hm, hdb, hr, hmemo⟩ := h hP
  have hwf' := hg.wf hwf
  have hmax := hg.toSim.maxVar
  obtain ⟨b, hb⟩ := skolem_const (q := q') hf hy1 (by rw [hg.quants]; exact hy)
    (by rw [hg.quants]; exact hcov)
  let gb : Gate := { kind := if b then .and else .or, inputs := [] }
  have hgb : ∀ τ, gb.eval τ = b := by
    intro τ; cases b <;> rfl
  have hvmax : v = q'.maxVar + 1 := by rw [hv, hmax]
  have hnew : ∀ σ, (q'.addGate gb).extend σ v = b := by
    intro σ; rw [hvmax, addGate_extend_new, hgb]
  have hyn' : y ≤ q'.numVars := by rw [hg.nv]; exact hyn
  have hyext : ∀ σ, (q'.addGate gb).extend σ y = σ y := fun σ =>
    extend_var (q'.addGate gb) σ (by simpa using hyn')
  refine ⟨q'.addGate gb, hg.addCopy rfl rfl, withCopy f νl y b, hb, fun σ hσ => ?_,
    fun id C hC => ⟨(hdb id C hC).1, fun σ hσ => ?_⟩, fun σ hσ => ?_, fun ha => ?_⟩
  · rw [addGate_matrix gb hwf']; exact hm σ (withCopy_imp hσ).1
  · rw [addGate_clause_eval q' gb σ (by rw [hmax]; exact hrange id C hC)]
    exact (hdb id C hC).2 σ (withCopy_imp hσ).1
  · intro y0 νl0 d hd hh
    rw [Std.HashMap.getElem?_insert] at hd
    split at hd
    · rename_i hkey
      have hk : (y, νl) = (y0, νl0) := by simpa using hkey
      cases hk
      cases hd
      rw [hnew]
      exact (withCopy_imp hσ).2 hh
    · rw [addGate_extend_ne q' gb σ (by have := htr _ d hd; omega)]
      exact hr σ (withCopy_imp hσ).1 y0 νl0 d hd hh
  · have hold := (hmemo ha).addGate gb (R' := fun σ => withCopy f νl y b σ = true)
      (fun σ hσ => (withCopy_imp hσ).1)
    refine ⟨hold.1.setImg (Or.inr ⟨?_, fun σ hσ hα => ?_⟩), hold.2⟩
    · show decide (v ≤ (q'.addGate gb).maxVar) = true
      rw [addGate_maxVar, hvmax]; simp
    · show (q'.addGate gb).extend σ y = ((q'.addGate gb).extend σ v == true)
      rw [hyext, hnew, (withCopy_imp hσ).2 (hν σ hα)]
      cases b <;> rfl

end InvW

/-- The invariant of the checker, for a proof about `q₀`. -/
structure StInv (q₀ : Qcir) (st : State) : Prop where
  good : st.env.Good
  sb : ∀ i, i ∈ st.copies → i < st.env.q.gates.size
  invC : InvW q₀.True st.env.cC (fun i => i ∈ st.copies) st.clauses st.tabC st.alpha
    (!st.term) st.memo
  invT : InvW q₀.dual.True st.env.cT (fun i => i ∈ st.copies) st.terms st.tabT st.alpha
    st.term st.memo
  rngC : DbRange st.env.q.maxVar st.clauses
  rngT : DbRange st.env.q.maxVar st.terms
  alpha : AlphaOk st.env.q st.alpha
  trC : TabRange st.env.q.maxVar st.tabC
  trT : TabRange st.env.q.maxVar st.tabT

/-- What a result means. -/
def Meaning (q : Qcir) (r : Bool) : Prop := if r then q.True else ¬ q.True

theorem meaning_true {q₀ : Qcir} (h : ¬ q₀.dual.True) : Meaning q₀ true := by
  simp only [Meaning, ite_true]
  exact Classical.not_not.mp fun hn => h ((dual_true _).mpr hn)

theorem inRange_negLit {n : Nat} {lits : List Lit} (h : inRange n lits = true) :
    ∀ l ∈ lits.map negLit, l.1 ≤ n := by
  intro l hl
  obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
  exact inRange_spec h l' hl'

theorem TabRange.mono {n k : Nat} {t : CopyTab} (h : TabRange n t) (hnk : n ≤ k) : TabRange k t :=
  fun key d hd => Nat.le_trans (h key d hd) hnk

theorem TabRange.insert {n : Nat} {t : CopyTab} (h : TabRange n t) {key : Nat × List Lit}
    {v : Nat} (hv : v ≤ n) : TabRange n (t.insert key v) := by
  intro k d hd
  rw [Std.HashMap.getElem?_insert] at hd
  split at hd
  · cases hd; exact hv
  · exact h k d hd

/-- A gate is added to the formula of the checker; the images of the kind of the current
assignment become `m'`. -/
theorem StInv.addGateWith {q₀ : Qcir} {st : State} (h : StInv q₀ st) {g : Gate} {e' : Env}
    (he : st.env.addGate g = some e') {m' : Memo} {tab' : DefTab}
    (hm' : ∀ (q' : Qcir) (f : Assignment → Bool), Sim st.env.q q' (fun i => i ∈ st.copies) →
      q'.wf = true → (∀ σ, f σ = true → RCopy q' st.ctab σ) →
      st.memo.Ok q' st.alpha (fun σ => f σ = true) →
      m'.Ok (q'.addGate g) st.alpha (fun σ => f σ = true)) :
    StInv q₀ { st with env := e', memo := m', tab := tab' } := by
  obtain ⟨hgood, hq⟩ := Env.addGate_spec h.good he
  have hmax : e'.q.maxVar = st.env.q.maxVar + 1 := by rw [hq]; exact addGate_maxVar _ _
  refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := h.sb i hi
    show i < e'.q.gates.size
    rw [hq]; simp only [Qcir.addGate, Array.size_push]; omega
  · show InvW _ { q := e'.q, cones := e'.conesC } _ _ _ _ _ _
    rw [hq]
    refine h.invC.addGate h.good.wf h.rngC h.trC g (fun q' hg => hg.addGate g h.sb) ?_
    intro q' f hg hwf' hr hmemo ha
    have hterm : st.term = false := by simpa using ha
    exact hm' q' f hg.toSim hwf' (by simpa [State.ctab, hterm] using hr) (hmemo ha)
  · show InvW _ { q := e'.q.dual, cones := e'.conesT } _ _ _ _ _ _
    rw [hq]
    refine InvW.addGate (c := st.env.cT) h.invT h.good.wfT
      (by show DbRange st.env.q.dual.maxVar _; rw [dual_maxVar]; exact h.rngT)
      (by show TabRange st.env.q.dual.maxVar _; rw [dual_maxVar]; exact h.trT) g
      (fun q' hg => hg.addGate g h.sb) ?_
    intro q' f hg hwf' hr hmemo ha
    have hterm : st.term = true := ha
    exact hm' q' f hg.toSim.undual hwf' (by simpa [State.ctab, hterm] using hr) (hmemo ha)
  · exact h.rngC.mono (by rw [hmax]; omega)
  · exact h.rngT.mono (by rw [hmax]; omega)
  · show AlphaOk e'.q st.alpha
    rw [hq]; exact h.alpha
  · exact h.trC.mono (by rw [hmax]; omega)
  · exact h.trT.mono (by rw [hmax]; omega)

theorem StInv.addGate {q₀ : Qcir} {st st' : State} (h : StInv q₀ st) {g : Gate}
    (he : st.addGate g = some st') : StInv q₀ st' := by
  unfold State.addGate at he
  split at he
  · cases he
  · rename_i e' he'
    cases he
    have := h.addGateWith (tab' := st.tab) he' (m' := { st.memo with imgs := st.memo.imgs.push .unknown })
      (fun q' f _ _ _ hmemo => hmemo.addGate g (fun _ hσ => hσ))
    exact this

theorem StInv.pad {q₀ : Qcir} :
    ∀ (k : Nat) {st st' : State}, StInv q₀ st → padState k st = some st' → StInv q₀ st'
  | 0, st, st', h, he => by
      simp only [padState, Option.some.injEq] at he
      subst he; exact h
  | k + 1, st, st', h, he => by
      simp only [padState] at he
      split at he
      · cases he
      · rename_i st1 he1
        exact StInv.pad k (h.addGate he1) he

/-- Computing images keeps the invariant. -/
theorem StInv.visit {q₀ : Qcir} {st : State} (h : StInv q₀ st) (ls : List Lit) :
    StInv q₀ (st.visit ls) := by
  refine { h with invC := ?_, invT := ?_ }
  · refine h.invC.setMemo fun q' f hg hr hmemo ha => ?_
    have hterm0 : (!st.term) = true := ha
    have hterm : st.term = false := by simpa using hterm0
    have ha := hterm0
    have hv := visit_ok (cones := st.env.conesC) (amask := st.amask) (tab := st.tab)
      (α := st.alpha) hg.toSim (hg.wf h.good.wf) hr visitFuel
      (ls.filterMap fun l => if st.env.q.numVars < l.1 then some (l.1 - (st.env.q.numVars + 1))
        else none) (hmemo ha)
    simp only [State.visit, State.ctab, hterm]
    exact ⟨ensureVars_ok hg.toSim hr ls hv.1, hv.2⟩
  · refine h.invT.setMemo fun q' f hg hr hmemo ha => ?_
    have hterm : st.term = true := ha
    have hv := visit_ok (cones := st.env.conesC) (amask := st.amask) (tab := st.tab)
      (α := st.alpha) hg.toSim.undual (hg.wf h.good.wfT) hr visitFuel
      (ls.filterMap fun l => if st.env.q.numVars < l.1 then some (l.1 - (st.env.q.numVars + 1))
        else none) (hmemo ha)
    simp only [State.visit, State.ctab, hterm]
    exact ⟨ensureVars_ok hg.toSim.undual hr ls hv.1, hv.2⟩

theorem stepGate_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) {v base : Nat}
    (hv : v = st.env.q.maxVar + 1) (hb : st.env.q.numVars < base) {st' : State}
    (h : stepGate st v base = .more st') : StInv q₀ st' := by
  unfold stepGate at h
  simp only at h
  split at h
  · cases h
  · rename_i hnc
    have hnc' : ¬ (base - (st.env.q.numVars + 1)) ∈ st.copies := by simpa using hnc
    split at h
    · cases h
    · rename_i gb hgb
      have hvis := hinv.visit gb.inputs
      split at h
      · rename_i c hfold
        split at h
        · cases h
        · rename_i e2 he2
          cases h
          have hidx : base - (st.env.q.numVars + 1) < st.env.q.gates.size :=
            (Array.getElem?_eq_some_iff.mp hgb).1
          have key := StInv.addGateWith (st := st.visit gb.inputs) hvis (g := { kind := gb.kind, inputs := c })
            (e' := e2) he2
            (m' := { vimgs := (st.visit gb.inputs).memo.vimgs,
                     imgs := setImg ((st.visit gb.inputs).memo.imgs.push .unknown)
                       (base - (st.env.q.numVars + 1)) (.lit (v, true)) })
            (tab' := st.tab.insert (gb.kind == GateKind.or, c) v) ?_
          · exact key
          · intro q' f hsim0 hwf' _ hmemo0
            have hsim : Sim st.env.q q' (fun i => i ∈ st.copies) := hsim0
            have hmemo : (st.visit gb.inputs).memo.Ok q' st.alpha (fun σ => f σ = true) := hmemo0
            have hold := hmemo.addGate { kind := gb.kind, inputs := c } (R' := fun σ => f σ = true)
              (fun _ hσ => hσ)
            have hgb' : q'.gates[base - (st.env.q.numVars + 1)]? = some gb := by
              rw [hsim.same _ hnc']; exact hgb
            have hl : imgLit st.env.q st.alpha (st.visit gb.inputs).memo.vimgs
                (st.visit gb.inputs).memo.imgs =
                imgLit q' st.alpha (st.visit gb.inputs).memo.vimgs
                  (st.visit gb.inputs).memo.imgs :=
              funext fun l => (imgLit_congr hsim.nv _ _ _ l).symm
            have hfold' := hfold
            rw [hl] at hfold'
            refine ⟨hold.1, hold.2.setImg (Or.inr ⟨?_, fun σ hR hσ => ?_⟩)⟩
            · show decide (v ≤ (q'.addGate _).maxVar) = true
              rw [addGate_maxVar, hsim.maxVar, hv]; simp
            · simp only [addGate_numVars]
              have hbase : q'.numVars + 1 + (base - (st.env.q.numVars + 1)) ≤ q'.maxVar := by
                rw [hsim.nv]; simp only [maxVar, hsim.nv, hsim.size]; omega
              rw [addGate_extend_ne _ _ σ (by omega)]
              have := fold_gate hwf' hmemo.1 hmemo.2 hgb' hR hσ
              rw [hfold'] at this
              simp only [FoldRes.Means] at this
              rw [this]
              show _ = ((q'.addGate _).extend σ v == true)
              have hv' : v = q'.maxVar + 1 := by rw [hv, hsim.maxVar]
              rw [hv', addGate_extend_new]
              unfold Gate.eval
              cases hk : gb.kind <;> simp
      all_goals cases h

theorem mem_restr {α : Alpha} {y u : Nat} {b : Bool} (hu1 : 1 ≤ u) (hu : u < y)
    (hb : α[u]? = some b) : (u, b) ∈ restr α y := by
  simp only [restr, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff]
  refine ⟨u - 1, by omega, b, ?_, ?_⟩
  · have e : u - 1 + 1 = u := by omega
    rw [e]; exact hb
  · have e : u - 1 + 1 = u := by omega
    rw [e]

theorem stepCopy_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) {v y : Nat}
    (hv : v = st.env.q.maxVar + 1) (hy1 : 1 ≤ y) (hyn : y ≤ st.env.q.numVars) {st' : State}
    (h : stepCopy st v y = .more st') : StInv q₀ st' := by
  unfold stepCopy at h
  split at h
  · rename_i hchk
    simp only [copyOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, bne_iff_ne, ne_eq] at hchk
    obtain ⟨hown, hall⟩ := hchk
    split at h
    · cases h
    · rename_i e2 he2
      cases h
      obtain ⟨hgood, hq⟩ := Env.addGate_spec hinv.good he2
      have hmax : e2.q.maxVar = st.env.q.maxVar + 1 := by rw [hq]; exact addGate_maxVar _ _
      have hS : (fun i => i ∈ st.copies.insert st.env.q.gates.size) =
          (fun i => i ∈ st.copies ∨ i = st.env.q.gates.size) := by
        funext i
        apply propext
        rw [Std.HashSet.mem_insert]
        constructor
        · rintro (h | h)
          · exact Or.inr (beq_iff_eq.mp h).symm
          · exact Or.inl h
        · rintro (h | h)
          · exact Or.inr h
          · exact Or.inl (by simp [h])
      have hν : ∀ σ, Holds st.alpha σ → holdsB (restr st.alpha y) σ = true :=
        fun σ hσ => holds_restr hσ y
      have hcovAll : ∀ u, 1 ≤ u → u < y →
          st.env.q.quants[u - 1]? = some (if st.term then Quant.ex else Quant.all) →
          ∃ b, (u, b) ∈ restr st.alpha y := by
        intro u hu1 hu hq'
        have := hall (u - 1) (by omega)
        rcases this with hne | hc
        · exact absurd hq' hne
        · have e : u - 1 + 1 = u := by omega
          rw [e] at hc
          rw [Std.HashMap.contains_eq_isSome_getElem?] at hc
          obtain ⟨b, hb⟩ : ∃ b, st.alpha[u]? = some b := by
            cases hget : st.alpha[u]? with
            | none => rw [hget] at hc; cases hc
            | some b => exact ⟨b, rfl⟩
          exact ⟨b, mem_restr hu1 hu hb⟩
      have hpassive : ∀ {P : Prop} {c : Ctx} {db : Db} {ctab : CopyTab} {cones' : Cones},
          InvW P c (fun i => i ∈ st.copies) db ctab st.alpha false st.memo → c.q.wf = true →
          c.q.gates.size = st.env.q.gates.size →
          DbRange c.q.maxVar db → TabRange c.q.maxVar ctab →
          InvW P { q := c.q.addGate { kind := .and, inputs := [] }, cones := cones' }
            (fun i => i ∈ st.copies ∨ i = st.env.q.gates.size) db ctab st.alpha false
            { vimgs := setImg st.memo.vimgs y (.lit (v, true)),
              imgs := st.memo.imgs.push .unknown } := by
        intro P c db ctab cones' hi hwf hsz hr ht
        refine hi.addGate hwf hr ht _ (fun q' hg => ?_) (fun _ _ _ _ _ _ ha => by cases ha)
        have := hg.addCopy (g := { kind := .and, inputs := [] })
          (g' := { kind := .and, inputs := [] }) rfl rfl
        rw [hsz] at this
        exact this
      cases hterm : st.term with
      | false =>
          rw [hterm] at hown hcovAll
          refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            show i < e2.q.gates.size
            rw [hq]; simp only [Qcir.addGate, Array.size_push]
            rcases Std.HashSet.mem_insert.mp hi with hi | hi
            · have : st.env.q.gates.size = i := by simpa using hi
              omega
            · have := hinv.sb i hi; omega
          · show InvW _ { q := e2.q, cones := e2.conesC } _ _ _ _ _ _
            simp only [hterm, Bool.not_false, ite_false, Bool.false_eq_true]
            rw [hq, hS]
            have hi := hinv.invC
            rw [hterm] at hi
            exact hi.copyVar hinv.good.wf hinv.rngC hinv.trC hy1 hyn hown
              (fun u hu1 hu hq' => hcovAll u hu1 hu hq') hν hv
          · show InvW _ { q := e2.q.dual, cones := e2.conesT } _ _ _ _ _ _
            simp only [hterm, ite_false, Bool.false_eq_true]
            rw [hq, hS]
            have hi := hinv.invT
            rw [hterm] at hi
            exact hpassive (c := st.env.cT) hi hinv.good.wfT rfl
              (by show DbRange st.env.q.dual.maxVar _; rw [dual_maxVar]; exact hinv.rngT) (by show TabRange st.env.q.dual.maxVar _; rw [dual_maxVar]; exact hinv.trT)
          · exact hinv.rngC.mono (by rw [hmax]; omega)
          · exact hinv.rngT.mono (by rw [hmax]; omega)
          · show AlphaOk e2.q st.alpha
            rw [hq]; exact hinv.alpha
          · simp only [hterm, ite_false, Bool.false_eq_true]
            exact (hinv.trC.mono (by rw [hmax]; omega)).insert (by rw [hmax]; omega)
          · simp only [hterm, ite_false, Bool.false_eq_true]
            exact hinv.trT.mono (by rw [hmax]; omega)
      | true =>
          rw [hterm] at hown hcovAll
          have hdq : ∀ (i : Nat) (qt : Quant), st.env.q.quants[i]? = some qt →
              st.env.q.dual.quants[i]? = some qt.dual := by
            intro i qt hqt
            simp only [Qcir.dual, Array.getElem?_map, hqt, Option.map_some]
          refine ⟨hgood, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro i hi
            show i < e2.q.gates.size
            rw [hq]; simp only [Qcir.addGate, Array.size_push]
            rcases Std.HashSet.mem_insert.mp hi with hi | hi
            · have : st.env.q.gates.size = i := by simpa using hi
              omega
            · have := hinv.sb i hi; omega
          · show InvW _ { q := e2.q, cones := e2.conesC } _ _ _ _ _ _
            simp only [hterm, Bool.not_true, ite_true]
            rw [hq, hS]
            have hi := hinv.invC
            rw [hterm] at hi
            exact hpassive (c := st.env.cC) hi hinv.good.wf rfl hinv.rngC hinv.trC
          · show InvW _ { q := e2.q.dual, cones := e2.conesT } _ _ _ _ _ _
            simp only [hterm, ite_true]
            rw [hq, hS]
            have hi := hinv.invT
            rw [hterm] at hi
            have hvT : v = st.env.cT.q.maxVar + 1 := by
              show v = st.env.q.dual.maxVar + 1
              rw [dual_maxVar]; exact hv
            exact InvW.copyVar (c := st.env.cT) hi hinv.good.wfT
              (by show DbRange st.env.q.dual.maxVar _; rw [dual_maxVar]; exact hinv.rngT) (by show TabRange st.env.q.dual.maxVar _; rw [dual_maxVar]; exact hinv.trT) hy1
              (by show y ≤ st.env.q.dual.numVars; rw [dual_numVars]; exact hyn)
              (hdq _ _ hown)
              (fun u hu1 hu hq' => hcovAll u hu1 hu (by
                have : st.env.q.dual.quants[u - 1]? = some Quant.all := hq'
                simp only [Qcir.dual, Array.getElem?_map] at this
                cases hqu : st.env.q.quants[u - 1]? with
                | none => rw [hqu] at this; cases this
                | some qt =>
                    rw [hqu] at this
                    cases qt
                    · rfl
                    · simp [Quant.dual] at this)) hν hvT
          · exact hinv.rngC.mono (by rw [hmax]; omega)
          · exact hinv.rngT.mono (by rw [hmax]; omega)
          · show AlphaOk e2.q st.alpha
            rw [hq]; exact hinv.alpha
          · simp only [hterm, ite_true]
            exact hinv.trC.mono (by rw [hmax]; omega)
          · simp only [hterm, ite_true]
            exact (hinv.trT.mono (by rw [hmax]; omega)).insert (by rw [hmax]; omega)
  · cases h

theorem stepGate_done {st : State} {v base : Nat} {r : Bool}
    (h : stepGate st v base = .done r) : False := by
  unfold stepGate at h
  simp only at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · split at h <;> cases h
      all_goals cases h

theorem stepCopy_done {st : State} {v y : Nat} {r : Bool}
    (h : stepCopy st v y = .done r) : False := by
  unfold stepCopy at h
  split at h
  · split at h <;> cases h
  · cases h

theorem stepExt_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) (v base : Nat) :
    (∀ st', stepExt st v base = .more st' → StInv q₀ st') ∧
      (∀ r, stepExt st v base = .done r → Meaning q₀ r) := by
  refine ⟨fun st' h => ?_, fun r h => ?_⟩
  · unfold stepExt at h
    simp only at h
    split at h
    · rename_i hchk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
      split at h
      · cases h
      · rename_i st1 hpad
        have h1 := StInv.pad _ hinv hpad
        split at h
        · rename_i hv
          have hv' : v = st1.env.q.maxVar + 1 := by simpa using hv
          split at h
          · rename_i hb
            exact stepCopy_sound h1 hv' hchk.1.2 hb h
          · rename_i hb
            exact stepGate_sound h1 hv' (by omega) h
        · cases h
    · cases h
  · unfold stepExt at h
    simp only at h
    split at h
    · split at h
      · cases h
      · split at h
        · split at h
          · exact (stepCopy_done h).elim
          · exact (stepGate_done h).elim
        · cases h
    · cases h

theorem stepInst_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) (id : Nat) (term : Bool)
    (premise : Nat) (lits : List Lit) :
    (∀ st', stepInst st id term premise lits = .more st' → StInv q₀ st') ∧
      (∀ r, stepInst st id term premise lits = .done r → Meaning q₀ r) := by
  unfold stepInst
  simp only
  split
  · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  · rename_i hpre
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true',
      Bool.not_eq_false, bne_iff_ne, ne_eq, Classical.not_not] at hpre
    obtain ⟨⟨_, hr⟩, hterm⟩ := hpre
    split
    · exact ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
    · rename_i K _
      have hvis := hinv.visit K
      have henv : (st.visit K).env = st.env := rfl
      cases term with
      | true =>
          have hst : st.term = true := hterm.symm
          have hstep : ∀ {C : List Lit},
              instOk st.env.cT st.terms st.alpha (st.visit K).memo.vimgs (st.visit K).memo.imgs C
                premise = true →
              InvW.StepOk st.env.cT (fun i => i ∈ st.copies) st.terms st.tabT st.alpha st.term
                (st.visit K).memo C := by
            intro C hok q' f hg hf _ hdb hr' hmemo
            have hwf' := hg.wf hinv.good.wfT
            have hm := hmemo hst
            refine instOk_sound (premise := premise) (c := { q := q', cones := st.env.conesT })
              ⟨hwf', hg.conesOk hinv.good.okT⟩
              (fun v b hvb => by
                show v ≤ q'.numVars
                rw [hg.nv]
                show v ≤ st.env.q.dual.numVars
                rw [dual_numVars]; exact hinv.alpha v b hvb)
              hm.1 hm.2 hf (fun _ hσ => hσ) hdb ?_
            rw [instOk_congr hg.quants hg.toSim.maxVar]
            exact hok
          simp only [ite_true]
          refine ⟨fun st' h => ?_, fun r h => ?_⟩
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hvis with
                  invT := hvis.invT.insert id (hstep hok)
                  rngT := hvis.rngT.insert (inRange_negLit hr) }
            · cases h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                exact meaning_true (hvis.invT.refute (hstep hok))
              · cases h
            · cases h
      | false =>
          have hst : st.term = false := hterm.symm
          have hstep : ∀ {C : List Lit},
              instOk st.env.cC st.clauses st.alpha (st.visit K).memo.vimgs
                (st.visit K).memo.imgs C premise = true →
              InvW.StepOk st.env.cC (fun i => i ∈ st.copies) st.clauses st.tabC st.alpha
                (!st.term) (st.visit K).memo C := by
            intro C hok q' f hg hf _ hdb hr' hmemo
            have hwf' := hg.wf hinv.good.wf
            have hm := hmemo (by simp [hst])
            refine instOk_sound (premise := premise) (c := { q := q', cones := st.env.conesC })
              ⟨hwf', hg.conesOk hinv.good.okC⟩
              (fun v b hvb => by
                show v ≤ q'.numVars
                rw [hg.nv]; exact hinv.alpha v b hvb)
              hm.1 hm.2 hf (fun _ hσ => hσ) hdb ?_
            rw [instOk_congr hg.quants hg.toSim.maxVar]
            exact hok
          simp only [Bool.false_eq_true, ite_false]
          refine ⟨fun st' h => ?_, fun r h => ?_⟩
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hvis with
                  invC := hvis.invC.insert id (hstep hok)
                  rngC := hvis.rngC.insert (inRange_spec hr) }
            · cases h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                simp only [Meaning]
                exact hvis.invC.refute (hstep hok)
              · cases h
            · cases h

theorem origStep {q : Qcir} {cones : Cones} {S : Nat → Prop} {db : Db} {ctab : CopyTab}
    {α : Alpha} {a : Bool} {m : Memo} {ins : Array LitSet} (hwf : q.wf = true)
    (hins : ins = mkInsets q) {gate : Nat} {C : List Lit} (hs : ¬ S (gate - (q.numVars + 1)))
    (hok : origOk q ins gate C = true) :
    InvW.StepOk { q := q, cones := cones } S db ctab α a m C := by
  intro q' f hg hf hm _ _ _
  have hok' : origOk q' (mkInsets q') gate C = true := by
    rw [hg.mkInsets, ← hins, hg.origOk ins C hs]; exact hok
  obtain ⟨hnt, hC⟩ := origOk_sound (hg.wf hwf) hok'
  exact ⟨hnt, f, hf, fun _ h => h, fun σ hσ => hC σ (hm σ hσ)⟩

theorem deriveStep {q : Qcir} {cones : Cones} {S : Nat → Prop} {db : Db} {ctab : CopyTab}
    {α : Alpha} {a : Bool} {m : Memo} (hwf : q.wf = true) (hcones : conesOk q cones = true)
    {C : List Lit} {ants : List Nat} (hok : derive { q := q, cones := cones } db C ants = true) :
    InvW.StepOk { q := q, cones := cones } S db ctab α a m C := by
  intro q' f hg hf _ hdb _ _
  exact derive_sound (c := { q := q', cones := cones }) ⟨hg.wf hwf, hg.conesOk hcones⟩ hf hdb
    (by rw [derive_congr hg.quants]; exact hok)

theorem step_sound {q₀ : Qcir} {st : State} (hinv : StInv q₀ st) (s : Step) :
    (∀ st', step st s = .more st' → StInv q₀ st') ∧
      (∀ r, step st s = .done r → Meaning q₀ r) := by
  cases s with
  | orig id term gate lits =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        split at h
        · cases h
        · rename_i hpre
          simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Bool.not_eq_true',
            Bool.not_eq_false] at hpre
          obtain ⟨⟨_, hr⟩, hnc⟩ := hpre
          have hnc' : ¬ (gate - (st.env.q.numVars + 1)) ∈ st.copies := by simpa using hnc
          split at h
          · split at h
            · rename_i hok; cases h
              exact { hinv with
                invT := hinv.invT.insert id (origStep (q := st.env.q.dual) hinv.good.wfT
                  (by rw [mkInsets_dual]; exact hinv.good.ins)
                  (by rw [dual_numVars]; exact hnc') hok)
                rngT := hinv.rngT.insert (inRange_negLit hr) }
            · cases h
          · split at h
            · rename_i hok; cases h
              exact { hinv with
                invC := hinv.invC.insert id (origStep hinv.good.wf hinv.good.ins hnc' hok)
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
                  invT := hinv.invT.insert id (deriveStep hinv.good.wfT hinv.good.okT hok)
                  rngT := hinv.rngT.insert (inRange_negLit hr) }
            · cases h
          · split at h
            · rename_i hok
              split at h
              · cases h
              · cases h
                exact { hinv with
                  invC := hinv.invC.insert id (deriveStep hinv.good.wf hinv.good.okC hok)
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
                exact meaning_true
                  (hinv.invT.refute (deriveStep hinv.good.wfT hinv.good.okT hok))
              · cases h
            · cases h
          · split at h
            · rename_i hok
              split at h
              · rename_i hemp
                cases h
                have hl : lits = [] := List.isEmpty_iff.mp hemp
                subst hl
                simp only [Meaning]
                exact hinv.invC.refute (deriveStep hinv.good.wf hinv.good.okC hok)
              · cases h
            · cases h
  | delete ids =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        cases h
        exact { hinv with
          invC := hinv.invC.erase ids, invT := hinv.invT.erase ids
          rngC := DbRange.eraseMany ids hinv.rngC, rngT := DbRange.eraseMany ids hinv.rngT }
      · simp only [step] at h
        cases h
  | assign lits =>
      refine ⟨fun st' h => ?_, fun r h => ?_⟩
      · simp only [step] at h
        split at h
        · rename_i hok
          cases h
          have hfresh : ∀ {P : Prop} {c : Ctx} {db : Db} {ctab : CopyTab} {a a' : Bool} {α' : Alpha},
              InvW P c (fun i => i ∈ st.copies) db ctab st.alpha a st.memo →
              c.q.numVars = st.env.q.numVars → c.q.gates.size = st.env.q.gates.size →
              InvW P c (fun i => i ∈ st.copies) db ctab α' a'
                { vimgs := Array.replicate (st.env.q.numVars + 1) .unknown,
                  imgs := Array.replicate st.env.q.gates.size .unknown } := by
            intro P c db ctab a a' α' hi hn hsz
            refine hi.setMemo fun q' f hg _ _ _ => ?_
            exact ⟨VImgsOk.unknown q' _ _ (by rw [hg.nv, hn]; exact Nat.le_refl _),
              ImgsOk.unknown q' _ _ (by rw [hg.size, hsz]; exact Nat.le_refl _)⟩
          exact { hinv with
            invC := hfresh hinv.invC rfl rfl
            invT := hfresh hinv.invT (dual_numVars _) rfl
            alpha := alphaOk_spec hok }
        · cases h
      · simp only [step] at h
        split at h <;> cases h
  | ext v base lits => exact stepExt_sound hinv v base
  | inst id term premise lits => exact stepInst_sound hinv id term premise lits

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

theorem InvW.init (q : Qcir) (cones : Cones) (a : Bool) :
    InvW q.True { q := q, cones := cones } (fun i => i ∈ (∅ : Std.HashSet Nat)) ∅ ∅ ∅ a
      ⟨#[], #[]⟩ := by
  intro hP
  refine ⟨q, ?_, q.matrix, hP, fun _ h => h, fun id C hC => by simp at hC,
    fun σ _ y νl d hd => by simp at hd, fun _ => ⟨⟨by simp, fun y im h => by simp at h⟩,
      ⟨by simp, fun i im h => by simp at h⟩⟩⟩
  exact { nv := rfl, size := rfl, same := fun _ _ => rfl, copy := fun _ _ h => by simp at h,
          copy' := fun _ _ h => by simp at h, ok := rfl, quants := rfl, output := rfl }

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
      sb := fun i hi => by simp at hi
      invC := InvW.init q _ _
      invT := InvW.init q.dual _ _
      rngC := DbRange.empty _
      rngT := DbRange.empty _
      alpha := fun v b hv => by simp at hv
      trC := fun k d hd => by simp at hd
      trT := fun k d hd => by simp at hd }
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
