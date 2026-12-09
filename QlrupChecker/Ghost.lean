/-
# QlrupChecker.Ghost — the formula with the values of the copies of variables (proved)

A copy of a variable under an assignment is a constant of the strategy (`QlrupChecker.Copy`).
The checker cannot know the constant, so its formula has a gate without inputs in its place,
and the invariant speaks about a *ghost*: the same formula with possibly other gates without
inputs at the places of the copies (`Ghost`). Everything the checker tests depends on the
inputs of the gates only, so it holds for the ghost as well.
-/
import QlrupChecker.AddGate

namespace Qlrup

open Qbf Qcir

/-- The gates of `q'` are those of `q`, except that at the indices in `S` both have a gate
without inputs. -/
structure Sim (q q' : Qcir) (S : Nat → Prop) : Prop where
  nv : q'.numVars = q.numVars
  size : q'.gates.size = q.gates.size
  same : ∀ i, ¬ S i → q'.gates[i]? = q.gates[i]?
  copy : ∀ i g, S i → q.gates[i]? = some g → g.inputs = []
  copy' : ∀ i g, S i → q'.gates[i]? = some g → g.inputs = []

/-- `q'` is `q` with possibly other gates without inputs at the indices in `S`. -/
structure Ghost (q q' : Qcir) (S : Nat → Prop) : Prop extends Sim q q' S where
  ok : q'.ok = q.ok
  quants : q'.quants = q.quants
  output : q'.output = q.output

namespace Sim

variable {q q' : Qcir} {S : Nat → Prop}

theorem maxVar (h : Sim q q' S) : q'.maxVar = q.maxVar := by
  simp only [Qcir.maxVar, h.nv, h.size]

/-- Corresponding gates have the same inputs. -/
theorem inputs (h : Sim q q' S) {i : Nat} {g g' : Gate} (hg : q.gates[i]? = some g)
    (hg' : q'.gates[i]? = some g') : g'.inputs = g.inputs := by
  by_cases hs : S i
  · rw [h.copy i g hs hg, h.copy' i g' hs hg']
  · rw [h.same i hs, hg] at hg'
    cases hg'; rfl

theorem get' (h : Sim q q' S) {i : Nat} {g : Gate} (hg : q.gates[i]? = some g) :
    ∃ g', q'.gates[i]? = some g' ∧ g'.inputs = g.inputs := by
  have hi : i < q'.gates.size := by rw [h.size]; exact (Array.getElem?_eq_some_iff.mp hg).1
  exact ⟨_, Array.getElem?_eq_getElem hi, h.inputs hg (Array.getElem?_eq_getElem hi)⟩

theorem get (h : Sim q q' S) {i : Nat} {g' : Gate} (hg' : q'.gates[i]? = some g') :
    ∃ g, q.gates[i]? = some g ∧ g'.inputs = g.inputs := by
  have hi : i < q.gates.size := by rw [← h.size]; exact (Array.getElem?_eq_some_iff.mp hg').1
  exact ⟨_, Array.getElem?_eq_getElem hi, h.inputs (Array.getElem?_eq_getElem hi) hg'⟩

end Sim

theorem Sim.of_dual {q q' : Qcir} {S : Nat → Prop} (h : Sim (Qcir.mk q.ok q.quants q.gates q.output) q' S) :
    Sim q q' S := h

/-! ## Well-formedness and masks -/

theorem gatesWf_of_get :
    ∀ (gs : List Gate) (k : Nat),
      (∀ i g, gs[i]? = some g → ∀ l ∈ g.inputs, 1 ≤ l.1 ∧ l.1 < k + i) → gatesWf k gs = true
  | [], _, _ => rfl
  | g :: gs, k, h => by
      simp only [gatesWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun l hl => by simpa using h 0 g rfl l hl, gatesWf_of_get gs (k + 1) ?_⟩
      intro i g' hg' l hl
      have := h (i + 1) g' (by simpa using hg') l hl
      vomega

namespace Ghost

variable {q q' : Qcir} {S : Nat → Prop}

theorem pre (h : Ghost q q' S) : q'.pre = q.pre := by simp only [Qcir.pre, h.quants]

theorem wf (h : Ghost q q' S) (hwf : q.wf = true) : q'.wf = true := by
  simp only [Qcir.wf, Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
  obtain ⟨⟨hok, hgs⟩, hout⟩ := hwf
  refine ⟨⟨by rw [h.ok]; exact hok, ?_⟩, ?_⟩
  · refine gatesWf_of_get _ _ fun i g' hg' l hl => ?_
    rw [Array.getElem?_toList] at hg'
    obtain ⟨g, hg, hin⟩ := h.toSim.get hg'
    rw [hin] at hl
    have := gatesWf_get hgs (i := i) (g := g) (by rw [Array.getElem?_toList]; exact hg) l hl
    rw [h.nv]; exact this
  · rw [h.output, h.toSim.maxVar]; exact hout

theorem conesOk (h : Ghost q q' S) {c : Cones} (hok : conesOk q c = true) :
    conesOk q' c = true := by
  simp only [Qlrup.conesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok ⊢
  refine ⟨fun i hi => ?_, by rw [h.quants]; exact hok.2⟩
  have hi' : i < q.gates.size := by rw [← h.size]; exact hi
  have hsome' : q'.gates[i]? = some q'.gates[i] := Array.getElem?_eq_getElem hi
  have hsome : q.gates[i]? = some q.gates[i] := Array.getElem?_eq_getElem hi'
  have hin := h.toSim.inputs hsome hsome'
  have h0 := hok.1 i hi'
  rw [hsome] at h0
  rw [hsome']
  simp only [h.nv, hin, Cones.ofGate] at h0 ⊢
  exact h0

theorem mkInsets (h : Ghost q q' S) : mkInsets q' = mkInsets q := by
  apply Array.ext
  · simp [Qlrup.mkInsets, h.size]
  · intro i h1 h2
    simp only [Qlrup.mkInsets, Array.size_map] at h1 h2
    simp only [Qlrup.mkInsets, Array.getElem_map]
    rw [h.toSim.inputs (Array.getElem?_eq_getElem h2) (Array.getElem?_eq_getElem h1)]

end Ghost

/-! ## Reduction and derivation only look at the prefix -/

theorem reduceList_congr {q q' : Qcir} (h : q'.quants = q.quants) (c : Cones) (R : List Lit) :
    reduceList q' c R = reduceList q c R := by
  obtain ⟨ok, qs, gs, out⟩ := q
  obtain ⟨ok', qs', gs', out'⟩ := q'
  simp only at h
  subst h
  rfl

theorem reduceSet_congr {q q' : Qcir} (h : q'.quants = q.quants) (c : Cones) (R : LitSet) :
    reduceSet { q := q', cones := c } R = reduceSet { q := q, cones := c } R := by
  simp only [reduceSet, reduceList_congr h]

theorem reduceIf_congr {q q' : Qcir} (h : q'.quants = q.quants) (c : Cones) (eager : Bool)
    (R : LitSet) :
    reduceIf { q := q', cones := c } eager R = reduceIf { q := q, cones := c } eager R := by
  simp only [reduceIf, reduceSet_congr h]

theorem chain_congr {q q' : Qcir} (h : q'.quants = q.quants) (c : Cones) (eager : Bool)
    (db : Db) :
    ∀ (as : List Nat) (R : LitSet),
      chain { q := q', cones := c } eager db R as = chain { q := q, cones := c } eager db R as
  | [], _ => rfl
  | a :: as, R => by
      simp only [chain]
      split
      · rfl
      · split
        · rfl
        · rw [reduceIf_congr h, chain_congr h c eager db as]

theorem derive_congr {q q' : Qcir} (h : q'.quants = q.quants) (c : Cones) (db : Db)
    (C : List Lit) (ants : List Nat) :
    derive { q := q', cones := c } db C ants = derive { q := q, cones := c } db C ants := by
  have hw : ∀ eager, deriveWith { q := q', cones := c } eager db C ants =
      deriveWith { q := q, cones := c } eager db C ants := by
    intro eager
    unfold deriveWith
    split
    · rfl
    · split
      · rfl
      · simp only [reduceIf_congr h, chain_congr h, reduceSet_congr h]
  simp only [derive, hw]

/-- The test for an original clause, for a gate that is not a copy. -/
theorem Ghost.origOk {q q' : Qcir} {S : Nat → Prop} (h : Ghost q q' S) (ins : Array LitSet)
    {gate : Nat} (C : List Lit) (hs : ¬ S (gate - (q.numVars + 1))) :
    origOk q' ins gate C = origOk q ins gate C := by
  simp only [Qlrup.origOk, h.output, h.nv, h.same _ hs]

/-! ## One more gate -/

theorem Sim.addGate {q q' : Qcir} {S : Nat → Prop} (h : Sim q q' S) (g : Gate)
    (hS : ∀ i, S i → i < q.gates.size) : Sim (q.addGate g) (q'.addGate g) S := by
  refine ⟨h.nv, by simp [Qcir.addGate, h.size], fun i hs => ?_, fun i g0 hs hg => ?_,
    fun i g0 hs hg => ?_⟩
  · simp only [Qcir.addGate, Array.getElem?_push, h.size]
    split
    · rfl
    · exact h.same i hs
  · have hi := hS i hs
    simp only [Qcir.addGate] at hg
    rw [Array.getElem?_push_lt hi] at hg
    exact h.copy i g0 hs (by rw [Array.getElem?_eq_getElem hi]; exact hg)
  · have hi : i < q'.gates.size := by rw [h.size]; exact hS i hs
    simp only [Qcir.addGate] at hg
    rw [Array.getElem?_push_lt hi] at hg
    exact h.copy' i g0 hs (by rw [Array.getElem?_eq_getElem hi]; exact hg)

theorem Ghost.addGate {q q' : Qcir} {S : Nat → Prop} (h : Ghost q q' S) (g : Gate)
    (hS : ∀ i, S i → i < q.gates.size) : Ghost (q.addGate g) (q'.addGate g) S :=
  { h.toSim.addGate g hS with ok := h.ok, quants := h.quants, output := h.output }

/-- A new copy of a variable: a gate without inputs in both, at a new index. -/
theorem Sim.addCopy {q q' : Qcir} {S : Nat → Prop} (h : Sim q q' S) {g g' : Gate}
    (hg : g.inputs = []) (hg' : g'.inputs = []) :
    Sim (q.addGate g) (q'.addGate g') (fun i => S i ∨ i = q.gates.size) := by
  refine ⟨h.nv, by simp [Qcir.addGate, h.size], fun i hs => ?_, fun i g0 hs hg0 => ?_,
    fun i g0 hs hg0 => ?_⟩
  · have hs1 : ¬ S i := fun x => hs (Or.inl x)
    have hs2 : i ≠ q.gates.size := fun x => hs (Or.inr x)
    simp only [Qcir.addGate, Array.getElem?_push, h.size, hs2, ite_false]
    exact h.same i hs1
  · simp only [Qcir.addGate, Array.getElem?_push] at hg0
    split at hg0
    · cases hg0; exact hg
    · rename_i hne
      rcases hs with hs | hs
      · exact h.copy i g0 hs hg0
      · exact absurd hs hne
  · simp only [Qcir.addGate, Array.getElem?_push, h.size] at hg0
    split at hg0
    · cases hg0; exact hg'
    · rename_i hne
      rcases hs with hs | hs
      · exact h.copy' i g0 hs hg0
      · exact absurd hs hne

theorem Ghost.addCopy {q q' : Qcir} {S : Nat → Prop} (h : Ghost q q' S) {g g' : Gate}
    (hg : g.inputs = []) (hg' : g'.inputs = []) :
    Ghost (q.addGate g) (q'.addGate g') (fun i => S i ∨ i = q.gates.size) :=
  { h.toSim.addCopy hg hg' with ok := h.ok, quants := h.quants, output := h.output }

theorem Ghost.refl (q : Qcir) : Ghost q q (fun _ => False) :=
  { nv := rfl, size := rfl, same := fun _ _ => rfl, copy := fun _ _ h => h.elim,
    copy' := fun _ _ h => h.elim, ok := rfl, quants := rfl, output := rfl }

end Qlrup
