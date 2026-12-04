/-
# QlrupChecker.Cone — what the value of a gate depends on (proved)

`Cones` holds, for every gate, a bit mask of variables (`masks`), and a bit mask of the
existential variables (`exMask`). `conesOk` is an executable test that the mask of a gate
contains the variables among its inputs and the masks of the gates among its inputs, and that
`exMask` contains every existential variable. If it succeeds, the value of a gate under
`q.extend σ` only depends on the values `σ` gives to the variables in the mask of the gate
(`extend_congr_mask`).

`mkCones` computes masks that pass the test; nothing is proved about it.
-/
import QlrupChecker.Tseitin

namespace Qlrup

open Qbf

namespace Qcir

/-! ## The extended assignment -/

theorem extendFrom_lt {k : Nat} {gs : List Gate} {σ : Assignment} {v : Nat} (h : v < k) :
    extendFrom k gs σ v = σ v := by
  induction gs generalizing k σ with
  | nil => rfl
  | cons g gs ih =>
      simp only [extendFrom]
      rw [ih (by vomega)]
      exact Assignment.set_other _ _ (by vomega)

theorem extendFrom_ge {k : Nat} {gs : List Gate} {σ : Assignment} {v : Nat}
    (h : k + gs.length ≤ v) : extendFrom k gs σ v = σ v := by
  induction gs generalizing k σ with
  | nil => rfl
  | cons g gs ih =>
      simp only [extendFrom]
      simp only [List.length_cons] at h
      rw [ih (by vomega)]
      exact Assignment.set_other _ _ (by vomega)

/-- Every gate has its value under the extended assignment. -/
theorem extendFrom_consistent {k : Nat} {gs : List Gate} (hwf : gatesWf k gs = true)
    (σ : Assignment) : Consistent k gs (extendFrom k gs σ) := by
  induction gs generalizing k σ with
  | nil => intro i g hg; simp at hg
  | cons g gs ih =>
      simp only [gatesWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨hin, hwf'⟩ := hwf
      have htail := ih hwf' (σ[k ↦ g.eval σ])
      intro i g' hg'
      cases i with
      | zero =>
          obtain rfl : g = g' := by simpa using hg'
          simp only [extendFrom, Nat.add_zero]
          rw [extendFrom_lt (by vomega), Assignment.set_same]
          refine gate_eval_congr g fun l hl => ?_
          have hlt := (hin l hl).2
          rw [extendFrom_lt (by vomega), Assignment.set_other _ _ (by vomega)]
      | succ i =>
          have := htail i g' (by simpa using hg')
          have e : k + (i + 1) = k + 1 + i := by vomega
          simp only [extendFrom]
          rw [e]; exact this

theorem extend_var (q : Qcir) (σ : Assignment) {v : Nat} (h : v ≤ q.numVars) :
    q.extend σ v = σ v :=
  extendFrom_lt (by vomega)

theorem extend_beyond (q : Qcir) (σ : Assignment) {v : Nat} (h : q.maxVar < v) :
    q.extend σ v = σ v := by
  refine extendFrom_ge ?_
  simp only [maxVar] at h
  simp only [Array.length_toList]
  omega

theorem extend_consistent {q : Qcir} (hwf : q.wf = true) (σ : Assignment) :
    Consistent (q.numVars + 1) q.gates.toList (q.extend σ) := by
  simp only [wf, Bool.and_eq_true] at hwf
  exact extendFrom_consistent hwf.1.2 σ

/-- The inputs of a gate have smaller numbers. -/
theorem gatesWf_get {k : Nat} {gs : List Gate} (hwf : gatesWf k gs = true) {i : Nat} {g : Gate}
    (hg : gs[i]? = some g) : ∀ l ∈ g.inputs, 1 ≤ l.1 ∧ l.1 < k + i := by
  induction gs generalizing k i with
  | nil => simp at hg
  | cons g' gs ih =>
      simp only [gatesWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨hin, hwf'⟩ := hwf
      cases i with
      | zero =>
          obtain rfl : g' = g := by simpa using hg
          intro l hl; simpa using hin l hl
      | succ i =>
          intro l hl
          have := ih hwf' (by simpa using hg) l hl
          vomega

end Qcir

open Qcir

/-! ## Masks -/

structure Cones where
  /-- Per gate, the variables its value depends on. -/
  masks : Array Nat
  /-- The existential variables. -/
  exMask : Nat
  deriving Inhabited

namespace Cones

/-- The mask of the gate at index `i`. -/
def mask (c : Cones) (i : Nat) : Nat := c.masks.getD i 0

/-- The mask of the gate with number `v`. -/
def ofGate (c : Cones) (q : Qcir) (v : Nat) : Nat := c.mask (v - (q.numVars + 1))

end Cones

/-- The mask of a gate, given the masks of the earlier gates. -/
def gateMask (n : Nat) (masks : Array Nat) (g : Gate) : Nat :=
  g.inputs.foldl (init := 0) fun m l =>
    if l.1 ≤ n then m ||| (1 <<< l.1) else m ||| masks.getD (l.1 - (n + 1)) 0

def mkCones (q : Qcir) : Cones := Id.run do
  let n := q.numVars
  let mut masks : Array Nat := Array.mkEmpty q.gates.size
  for g in q.gates do
    masks := masks.push (gateMask n masks g)
  let mut ex : Nat := 0
  for h : i in [0:q.quants.size] do
    if q.quants[i]'h.2.1 == Quant.ex then ex := ex ||| (1 <<< (i + 1))
  return { masks, exMask := ex }

/-- The executable validity test. -/
def conesOk (q : Qcir) (c : Cones) : Bool :=
  (List.range q.gates.size).all (fun i =>
    match q.gates[i]? with
    | none => false
    | some g => g.inputs.all fun l =>
        if l.1 ≤ q.numVars then (c.mask i).testBit l.1
        else (c.ofGate q l.1 ||| c.mask i) == c.mask i) &&
  (List.range q.quants.size).all (fun i =>
    q.quants[i]? != some Quant.ex || c.exMask.testBit (i + 1))

theorem conesOk_var {q : Qcir} {c : Cones} (h : conesOk q c = true) {i : Nat} {g : Gate}
    (hg : q.gates[i]? = some g) {l : Lit} (hl : l ∈ g.inputs) (hv : l.1 ≤ q.numVars) :
    (c.mask i).testBit l.1 = true := by
  simp only [conesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hi : i < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
  have := h.1 i hi
  rw [hg] at this
  have := List.all_eq_true.mp this l hl
  simpa [hv] using this

theorem conesOk_gate {q : Qcir} {c : Cones} (h : conesOk q c = true) {i : Nat} {g : Gate}
    (hg : q.gates[i]? = some g) {l : Lit} (hl : l ∈ g.inputs) (hv : ¬ l.1 ≤ q.numVars)
    {v : Nat} (hbit : (c.ofGate q l.1).testBit v = true) : (c.mask i).testBit v = true := by
  simp only [conesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hi : i < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
  have := h.1 i hi
  rw [hg] at this
  have := List.all_eq_true.mp this l hl
  simp only [hv, ite_false, beq_iff_eq] at this
  rw [← this, Nat.testBit_or, hbit, Bool.true_or]

theorem conesOk_ex {q : Qcir} {c : Cones} (h : conesOk q c = true) {i : Nat}
    (hq : q.quants[i]? = some Quant.ex) : c.exMask.testBit (i + 1) = true := by
  simp only [conesOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  have hi : i < q.quants.size := (Array.getElem?_eq_some_iff.mp hq).1
  have := h.2 i hi
  simpa [hq] using this

/-- The value of a gate only depends on the variables in its mask. -/
theorem extend_congr_mask {q : Qcir} (hwf : q.wf = true) {c : Cones} (hok : conesOk q c = true)
    {σ₁ σ₂ : Assignment} :
    ∀ (i : Nat) (g : Gate), q.gates[i]? = some g →
      (∀ v, v ≤ q.numVars → (c.mask i).testBit v = true → σ₁ v = σ₂ v) →
      q.extend σ₁ (q.numVars + 1 + i) = q.extend σ₂ (q.numVars + 1 + i) := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro g hg hagree
    have hg' : q.gates.toList[i]? = some g := by rw [Array.getElem?_toList]; exact hg
    rw [extend_consistent hwf σ₁ i g hg', extend_consistent hwf σ₂ i g hg']
    refine gate_eval_congr g fun l hl => ?_
    have hwfg : gatesWf (q.numVars + 1) q.gates.toList = true := by
      simp only [wf, Bool.and_eq_true] at hwf; exact hwf.1.2
    have hlt := (gatesWf_get hwfg hg' l hl).2
    by_cases hv : l.1 ≤ q.numVars
    · rw [extend_var q σ₁ hv, extend_var q σ₂ hv]
      exact hagree _ hv (conesOk_var hok hg hl hv)
    · have hj : l.1 - (q.numVars + 1) < i := by vomega
      have hjs : l.1 - (q.numVars + 1) < q.gates.size :=
        Nat.lt_trans hj (Array.getElem?_eq_some_iff.mp hg).1
      have hgj : q.gates[l.1 - (q.numVars + 1)]? = some q.gates[l.1 - (q.numVars + 1)] :=
        Array.getElem?_eq_getElem hjs
      have e : q.numVars + 1 + (l.1 - (q.numVars + 1)) = l.1 := by vomega
      have := ih _ hj _ hgj fun v hvn hbit =>
        hagree v hvn (conesOk_gate hok hg hl hv (by simpa [Cones.ofGate] using hbit))
      rw [e] at this
      exact this

end Qlrup
