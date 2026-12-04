/-
# QlrupChecker.Tseitin — the clauses of gates (proved)

For a formula `q`, `q.tseitin` is the CNF consisting of the output literal and the clauses that
define each gate, over the variables of `q` and one variable per gate. Original clauses of a
proof are checked against these clauses (`QlrupChecker.Check`).

An assignment that gives every gate its value satisfies the clauses of the gates
(`tseitinFrom_eval`), and with a true output the whole encoding (`tseitin_eval`). The value of
the matrix only depends on the variables (`matrix_congr`).
-/
import QlrupChecker.Qcir

namespace Qlrup

open Qbf

namespace Qcir

/-! ## The encoding -/

def negLit (l : Lit) : Lit := (l.1, !l.2)

/-- The clauses defining gate number `num`. -/
def _root_.Qlrup.Gate.clauses (g : Gate) (num : Nat) : List (CNF.Clause Var) :=
  match g.kind with
  | .and => ((num, true) :: g.inputs.map negLit) :: g.inputs.map fun l => [(num, false), l]
  | .or => ((num, false) :: g.inputs) :: g.inputs.map fun l => [(num, true), negLit l]

def tseitinFrom : Nat → List Gate → List (CNF.Clause Var)
  | _, [] => []
  | k, g :: gs => g.clauses k ++ tseitinFrom (k + 1) gs

def tseitinClauses (q : Qcir) : List (CNF.Clause Var) :=
  [q.output] :: tseitinFrom (q.numVars + 1) q.gates.toList

def tseitin (q : Qcir) : CNF Var := { clauses := q.tseitinClauses.toArray }

/-! ## Evaluation lemmas -/

theorem litVal_congr {σ₁ σ₂ : Assignment} {l : Lit} (h : σ₁ l.1 = σ₂ l.1) :
    litVal σ₁ l = litVal σ₂ l := by
  simp [litVal, h]

theorem litVal_negLit (σ : Assignment) (l : Lit) : litVal σ (negLit l) = !litVal σ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : σ v <;> simp [litVal, negLit, h]

theorem clause_eval_eq (σ : Assignment) (C : CNF.Clause Var) :
    CNF.Clause.eval σ C = C.any (litVal σ) := by
  induction C with
  | nil => rfl
  | cons l C ih => simp [CNF.Clause.eval_cons, ih, litVal]

theorem gate_eval_congr {σ₁ σ₂ : Assignment} (g : Gate)
    (h : ∀ l ∈ g.inputs, σ₁ l.1 = σ₂ l.1) : g.eval σ₁ = g.eval σ₂ := by
  have hl : ∀ l ∈ g.inputs, litVal σ₁ l = litVal σ₂ l := fun l hl => litVal_congr (h l hl)
  unfold Gate.eval
  cases g.kind
  · rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    exact ⟨fun h l hm => hl l hm ▸ h l hm, fun h l hm => (hl l hm).symm ▸ h l hm⟩
  · rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true]
    exact ⟨fun ⟨l, hm, h⟩ => ⟨l, hm, hl l hm ▸ h⟩, fun ⟨l, hm, h⟩ => ⟨l, hm, (hl l hm).symm ▸ h⟩⟩

/-- The gates `gs`, numbered from `k`, have their values under `σ`. -/
def Consistent (k : Nat) (gs : List Gate) (σ : Assignment) : Prop :=
  ∀ i g, gs[i]? = some g → σ (k + i) = g.eval σ

theorem Consistent.tail {k : Nat} {g : Gate} {gs : List Gate} {σ : Assignment}
    (h : Consistent k (g :: gs) σ) : Consistent (k + 1) gs σ := by
  intro i g' hg'
  have := h (i + 1) g' (by simpa using hg')
  have e : k + 1 + i = k + (i + 1) := by omega
  rw [e]; exact this

theorem extendFrom_fix {k : Nat} {gs : List Gate} {σ : Assignment}
    (h : Consistent k gs σ) : extendFrom k gs σ = σ := by
  induction gs generalizing k with
  | nil => rfl
  | cons g gs ih =>
      have h0 : σ k = g.eval σ := by simpa using h 0 g rfl
      have hset : σ[k ↦ g.eval σ] = σ := by
        funext y
        by_cases hy : y = k
        · subst hy; simp [h0]
        · simp [Assignment.set_other _ _ hy]
      simp only [extendFrom, hset]
      exact ih h.tail

/-- The clauses of a gate hold under an assignment that gives the gate its value. -/
theorem gate_clauses_eval {g : Gate} {num : Nat} {σ : Assignment} (h : σ num = g.eval σ) :
    ∀ C ∈ g.clauses num, CNF.Clause.eval σ C = true := by
  intro C hC
  rw [clause_eval_eq]
  unfold Gate.clauses at hC
  unfold Gate.eval at h
  cases hk : g.kind <;> simp only [hk] at hC h
  · -- and
    rcases List.mem_cons.mp hC with rfl | hC
    · by_cases hall : g.inputs.all (litVal σ) = true
      · simp [litVal, h, hall]
      · simp only [Bool.not_eq_true] at hall
        obtain ⟨l, hl, hlv⟩ : ∃ l ∈ g.inputs, litVal σ l = false := by
          simpa using hall
        simp only [List.any_cons, Bool.or_eq_true, List.any_eq_true, List.mem_map]
        exact Or.inr ⟨negLit l, ⟨l, hl, rfl⟩, by simp [litVal_negLit, hlv]⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hC
      by_cases hlv : litVal σ l = true
      · simp [hlv]
      · have hall : g.inputs.all (litVal σ) = false := by
          simp only [Bool.not_eq_true] at hlv
          exact List.all_eq_false.mpr ⟨l, hl, by simp [hlv]⟩
        simp [litVal, h, hall]
  · -- or
    rcases List.mem_cons.mp hC with rfl | hC
    · by_cases hany : g.inputs.any (litVal σ) = true
      · simp [hany]
      · simp only [Bool.not_eq_true] at hany
        simp [litVal, h, hany]
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hC
      by_cases hlv : litVal σ l = true
      · have hany : g.inputs.any (litVal σ) = true := List.any_eq_true.mpr ⟨l, hl, hlv⟩
        simp [litVal, h, hany]
      · simp only [Bool.not_eq_true] at hlv
        simp [litVal_negLit, hlv]

theorem tseitinFrom_eval {k : Nat} {gs : List Gate} {σ : Assignment}
    (h : Consistent k gs σ) : ∀ C ∈ tseitinFrom k gs, CNF.Clause.eval σ C = true := by
  induction gs generalizing k with
  | nil => intro C hC; cases hC
  | cons g gs ih =>
      intro C hC
      rcases List.mem_append.mp hC with hC | hC
      · exact gate_clauses_eval (by simpa using h 0 g rfl) C hC
      · exact ih h.tail C hC

theorem mem_tseitinFrom {k : Nat} {gs : List Gate} {i : Nat} {g : Gate}
    (hg : gs[i]? = some g) : ∀ C ∈ g.clauses (k + i), C ∈ tseitinFrom k gs := by
  induction gs generalizing k i with
  | nil => simp at hg
  | cons g' gs ih =>
      intro C hC
      cases i with
      | zero =>
          obtain rfl : g' = g := by simpa using hg
          exact List.mem_append.mpr (Or.inl (by simpa using hC))
      | succ i =>
          refine List.mem_append.mpr (Or.inr (ih (k := k + 1) (by simpa using hg) C ?_))
          have : k + 1 + i = k + (i + 1) := by omega
          rw [this]; exact hC

theorem cnf_eval_tseitin {q : Qcir} {σ : Assignment} :
    CNF.eval σ q.tseitin = true ↔ ∀ C ∈ q.tseitinClauses, CNF.Clause.eval σ C = true := by
  simp [tseitin, CNF.eval]

/-- An assignment that gives every gate its value and makes the output true satisfies the
encoding. -/
theorem tseitin_eval {q : Qcir} {σ : Assignment}
    (hc : Consistent (q.numVars + 1) q.gates.toList σ) (hout : litVal σ q.output = true) :
    CNF.eval σ q.tseitin = true := by
  rw [cnf_eval_tseitin]
  intro C hC
  rcases List.mem_cons.mp hC with rfl | hC
  · rw [clause_eval_eq]; simp [hout]
  · exact tseitinFrom_eval hc C hC

/-! ## The matrix only depends on the variables -/

theorem extendFrom_congr {k : Nat} {gs : List Gate} {σ₁ σ₂ : Assignment}
    (hwf : gatesWf k gs = true) (h : ∀ v, v < k → σ₁ v = σ₂ v) :
    ∀ v, v < k + gs.length → extendFrom k gs σ₁ v = extendFrom k gs σ₂ v := by
  induction gs generalizing k σ₁ σ₂ with
  | nil => intro v hv; exact h v (by simpa using hv)
  | cons g gs ih =>
      simp only [gatesWf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
      obtain ⟨hin, hwf'⟩ := hwf
      have he : g.eval σ₁ = g.eval σ₂ := gate_eval_congr g fun l hl => h _ (hin l hl).2
      intro v hv
      simp only [extendFrom]
      refine ih hwf' ?_ v (by simp only [List.length_cons] at hv; omega)
      intro w hw
      by_cases hwk : w = k
      · subst hwk; simp [he]
      · rw [Assignment.set_other _ _ hwk, Assignment.set_other _ _ hwk]
        exact h w (by omega)

theorem matrix_congr {q : Qcir} (hwf : q.wf = true) {σ₁ σ₂ : Assignment}
    (h : ∀ v, v ≤ q.numVars → σ₁ v = σ₂ v) : q.matrix σ₁ = q.matrix σ₂ := by
  simp only [wf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  obtain ⟨⟨_, hg⟩, _, hout⟩ := hwf
  unfold matrix
  refine litVal_congr (extendFrom_congr hg (fun v hv => h v (by omega)) _ ?_)
  simp only [maxVar] at hout
  simp only [Array.length_toList]
  vomega

theorem evalPrefixF_congr {f : Assignment → Bool} {n : Nat}
    (hf : ∀ σ₁ σ₂ : Assignment, (∀ v, v ≤ n → σ₁ v = σ₂ v) → f σ₁ = f σ₂) :
    ∀ (p : Prefix) (σ₁ σ₂ : Assignment), (∀ v, v ≤ n → σ₁ v = σ₂ v) →
      evalPrefixF p σ₁ f → evalPrefixF p σ₂ f
  | [], σ₁, σ₂, h, he => by
      simp only [evalPrefixF] at he ⊢
      rw [← hf σ₁ σ₂ h]; exact he
  | (qt, x) :: p, σ₁, σ₂, h, he => by
      have hset : ∀ b : Bool, ∀ v, v ≤ n → σ₁[x ↦ b] v = σ₂[x ↦ b] v := by
        intro b v hv
        by_cases hvx : v = x
        · subst hvx; simp
        · rw [Assignment.set_other _ _ hvx, Assignment.set_other _ _ hvx]; exact h v hv
      cases qt with
      | ex =>
          obtain ⟨b, hb⟩ := he
          exact ⟨b, evalPrefixF_congr hf p _ _ (hset b) hb⟩
      | all =>
          intro b
          exact evalPrefixF_congr hf p _ _ (hset b) (he b)

end Qcir

end Qlrup
