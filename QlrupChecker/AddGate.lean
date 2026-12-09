/-
# QlrupChecker.AddGate — a formula with one more gate (proved)

Lazy expansion (miniQU `--expand`, `--expanddual`) introduces copies of gates under an
assignment of variables. A copy is a gate of its own: a conjunction or disjunction of literals
over the variables, the gates and the earlier copies. The checker appends it to the formula.
This file shows that nothing changes for the formula so far: its truth, the values of its
gates, the well-formedness and the masks.
-/
import QlrupChecker.Check

namespace Qlrup

open Qbf Qcir

namespace Qcir

/-- The formula with the additional gate `g`, which gets the number `q.maxVar + 1`. -/
def addGate (q : Qcir) (g : Gate) : Qcir := { q with gates := q.gates.push g }

@[simp] theorem addGate_numVars (q : Qcir) (g : Gate) : (q.addGate g).numVars = q.numVars := rfl

@[simp] theorem addGate_maxVar (q : Qcir) (g : Gate) : (q.addGate g).maxVar = q.maxVar + 1 := by
  simp only [addGate, maxVar, numVars, Array.size_push]
  omega

@[simp] theorem addGate_pre (q : Qcir) (g : Gate) : (q.addGate g).pre = q.pre := rfl

@[simp] theorem addGate_output (q : Qcir) (g : Gate) : (q.addGate g).output = q.output := rfl

theorem extendFrom_append (g : Gate) :
    ∀ (gs : List Gate) (k : Nat) (σ : Assignment),
      extendFrom k (gs ++ [g]) σ =
        (extendFrom k gs σ)[k + gs.length ↦ g.eval (extendFrom k gs σ)]
  | [], k, σ => by simp [extendFrom]
  | g' :: gs, k, σ => by
      simp only [List.cons_append, extendFrom, List.length_cons]
      rw [extendFrom_append g gs (k + 1)]
      have e : k + 1 + gs.length = k + (gs.length + 1) := by omega
      rw [e]

/-- The values under the longer formula: those under `q`, and the value of the new gate. -/
theorem addGate_extend (q : Qcir) (g : Gate) (σ : Assignment) :
    (q.addGate g).extend σ = (q.extend σ)[q.maxVar + 1 ↦ g.eval (q.extend σ)] := by
  simp only [extend, addGate, numVars, Array.toList_push, extendFrom_append, maxVar,
    Array.length_toList]
  have e : q.quants.size + 1 + q.gates.size = q.quants.size + q.gates.size + 1 := by omega
  rw [e]

theorem addGate_extend_ne (q : Qcir) (g : Gate) (σ : Assignment) {v : Nat}
    (h : v ≠ q.maxVar + 1) : (q.addGate g).extend σ v = q.extend σ v := by
  rw [addGate_extend]
  exact Assignment.set_other _ _ h

theorem addGate_extend_new (q : Qcir) (g : Gate) (σ : Assignment) :
    (q.addGate g).extend σ (q.maxVar + 1) = g.eval (q.extend σ) := by
  rw [addGate_extend]
  exact Assignment.set_same _ _ _

/-- The inputs of the gate are variables or gates of `q`. -/
def inputsOk (q : Qcir) (g : Gate) : Bool :=
  g.inputs.all fun l => decide (1 ≤ l.1) && decide (l.1 ≤ q.maxVar)

theorem gatesWf_append (g : Gate) :
    ∀ (gs : List Gate) (k : Nat),
      gatesWf k (gs ++ [g]) =
        (gatesWf k gs && g.inputs.all (fun l => decide (1 ≤ l.1) && decide (l.1 < k + gs.length)))
  | [], k => by simp [gatesWf]
  | g' :: gs, k => by
      simp only [List.cons_append, gatesWf, List.length_cons]
      rw [gatesWf_append g gs (k + 1)]
      have e : k + 1 + gs.length = k + (gs.length + 1) := by omega
      rw [e, Bool.and_assoc]

theorem addGate_wf {q : Qcir} {g : Gate} (hwf : q.wf = true) (hg : inputsOk q g = true) :
    (q.addGate g).wf = true := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf ⊢
  obtain ⟨⟨hok, hgs⟩, hout⟩ := hwf
  refine ⟨⟨hok, ?_⟩, hout.1, ?_⟩
  · simp only [addGate, numVars, Array.toList_push]
    rw [gatesWf_append]
    simp only [Bool.and_eq_true]
    refine ⟨hgs, ?_⟩
    simp only [inputsOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
    intro l hl
    have := hg l hl
    simp only [maxVar, numVars] at this
    simp only [Array.length_toList]
    vomega
  · rw [addGate_maxVar, addGate_output]
    have := hout.2
    vomega

theorem addGate_matrix {q : Qcir} (g : Gate) (hwf : q.wf = true) (σ : Assignment) :
    (q.addGate g).matrix σ = q.matrix σ := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hout := hwf.2.2
  simp only [matrix, litVal, addGate_output]
  rw [addGate_extend_ne q g σ (by vomega)]

/-- The longer formula is true iff `q` is. -/
theorem addGate_true {q : Qcir} (g : Gate) (hwf : q.wf = true) :
    (q.addGate g).True ↔ q.True := by
  have hm : (q.addGate g).matrix = q.matrix := funext (addGate_matrix g hwf)
  unfold True
  rw [addGate_pre, hm]

/-- A clause over the variables and gates of `q` has the same value. -/
theorem addGate_clause_eval (q : Qcir) (g : Gate) (σ : Assignment) {C : List Lit}
    (hC : ∀ l ∈ C, l.1 ≤ q.maxVar) :
    CNF.Clause.eval ((q.addGate g).extend σ) C = CNF.Clause.eval (q.extend σ) C := by
  unfold CNF.Clause.eval
  refine any_congr_mem fun l hl => ?_
  have := hC l hl
  obtain ⟨v, b⟩ := l
  show ((q.addGate g).extend σ v == b) = (q.extend σ v == b)
  rw [addGate_extend_ne q g σ (by vomega)]

end Qcir

/-! ## Masks -/

/-- The masks with one more gate. -/
def Cones.push (c : Cones) (m : Nat) : Cones := { c with masks := c.masks.push m }

/-- The mask `m` contains the variables among the inputs of `g` and the masks of the gates
among them. -/
def newGateOk (q : Qcir) (c : Cones) (g : Gate) (m : Nat) : Bool :=
  g.inputs.all fun l =>
    if l.1 ≤ q.numVars then m.testBit l.1 else (c.ofGate q l.1 ||| m) == m

theorem Cones.mask_push_lt (c : Cones) (m : Nat) {i : Nat} (h : i < c.masks.size) :
    (c.push m).mask i = c.mask i := by
  simp only [Cones.mask, Cones.push, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]

theorem Cones.mask_push_eq (c : Cones) (m : Nat) : (c.push m).mask c.masks.size = m := by
  simp [Cones.mask, Cones.push, Array.getD_eq_getD_getElem?]

theorem conesOk_addGate {q : Qcir} {c : Cones} {g : Gate} {m : Nat} (hwf : q.wf = true)
    (hsz : c.masks.size = q.gates.size) (hok : conesOk q c = true)
    (hg : inputsOk q g = true) (hnew : newGateOk q c g m = true) :
    conesOk (q.addGate g) (c.push m) = true := by
  have hwfg : gatesWf (q.numVars + 1) q.gates.toList = true := by
    simp only [wf, Bool.and_eq_true] at hwf; exact hwf.1.2
  simp only [conesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hok ⊢
  refine ⟨?_, hok.2⟩
  intro i hi
  simp only [addGate, Array.size_push] at hi
  by_cases hlt : i < q.gates.size
  · have h := hok.1 i hlt
    have hsome : q.gates[i]? = some q.gates[i] := Array.getElem?_eq_getElem hlt
    have hgi : (q.addGate g).gates[i]? = some q.gates[i] := by
      simp only [addGate]; exact Array.getElem?_push_lt hlt
    rw [hgi]
    rw [hsome] at h
    simp only [List.all_eq_true] at h ⊢
    intro l hl
    have hl' := h l hl
    have hin := gatesWf_get hwfg (i := i) (g := q.gates[i])
      (by rw [Array.getElem?_toList]; exact hsome) l hl
    rw [Cones.mask_push_lt c m (by omega)]
    by_cases hv : l.1 ≤ q.numVars
    · simpa [hv] using hl'
    · have e : (c.push m).ofGate (q.addGate g) l.1 = c.ofGate q l.1 := by
        simp only [Cones.ofGate, addGate_numVars]
        exact Cones.mask_push_lt c m (by vomega)
      simp only [addGate_numVars, hv, ite_false, e]
      simpa [hv] using hl'
  · have hi' : i = q.gates.size := by omega
    subst hi'
    have hgi : (q.addGate g).gates[q.gates.size]? = some g := by
      simp [addGate]
    rw [hgi]
    simp only [List.all_eq_true]
    intro l hl
    simp only [newGateOk, List.all_eq_true] at hnew
    have hl' := hnew l hl
    simp only [inputsOk, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
    have hin := hg l hl
    have hm : (c.push m).mask q.gates.size = m := by rw [← hsz]; exact Cones.mask_push_eq c m
    rw [hm]
    by_cases hv : l.1 ≤ q.numVars
    · simpa [hv] using hl'
    · have e : (c.push m).ofGate (q.addGate g) l.1 = c.ofGate q l.1 := by
        simp only [Cones.ofGate, addGate_numVars]
        refine Cones.mask_push_lt c m ?_
        simp only [maxVar] at hin
        vomega
      simp only [addGate_numVars, hv, ite_false, e]
      simpa [hv] using hl'

theorem mkInsets_addGate (q : Qcir) (g : Gate) :
    mkInsets (q.addGate g) =
      (mkInsets q).push (if g.inputs.length > wideGate then Std.HashSet.ofList g.inputs else ∅) := by
  simp [mkInsets, addGate, Array.map_push]

end Qlrup
