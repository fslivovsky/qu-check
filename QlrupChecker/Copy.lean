/-
# QlrupChecker.Copy — the value of a variable under an assignment (proved)

A copy of an existential variable `y` under an assignment `ν` of the universal variables before
it stands for the value that `y` takes when those variables have the values of `ν`. If `ν`
assigns *all* universal variables before `y`, that value is a constant of the strategy: a true
formula stays true when its matrix is strengthened by "if `ν` holds then `y = b`", for one of
the two values `b` (`skolem_const`).
-/
import QlrupChecker.Check

namespace Qlrup

open Qbf Qcir

/-- The play agrees with the literals. -/
def holdsB (νl : List Lit) (σ : Assignment) : Bool := νl.all fun l => σ l.1 == l.2

theorem holdsB_spec {νl : List Lit} {σ : Assignment} :
    holdsB νl σ = true ↔ ∀ l ∈ νl, σ l.1 = l.2 := by
  simp [holdsB]

/-- The matrix `f`, and: if `νl` holds then `y` is `b`. -/
def withCopy (f : Assignment → Bool) (νl : List Lit) (y : Nat) (b : Bool) (σ : Assignment) :
    Bool :=
  f σ && (!holdsB νl σ || σ y == b)

theorem withCopy_imp {f : Assignment → Bool} {νl : List Lit} {y : Nat} {b : Bool}
    {σ : Assignment} (h : withCopy f νl y b σ = true) :
    f σ = true ∧ (holdsB νl σ = true → σ y = b) := by
  simp only [withCopy, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  refine ⟨h.1, fun hh => ?_⟩
  rcases h.2 with h2 | h2
  · rw [hh] at h2; cases h2
  · exact h2

/-- The variables of a prefix that starts at `k` are at least `k`. -/
theorem mem_prefixFrom_ge {qs : List Quant} {k : Nat} {x : Quant × Var}
    (h : x ∈ prefixFrom k qs) : k ≤ x.2 := by
  induction qs generalizing k with
  | nil => simp [prefixFrom] at h
  | cons qt qs ih =>
      simp only [prefixFrom, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ k) (ih h)

/-- A play only changes the variables of the prefix; what holds of all such plays where `f`
does can replace `f`. -/
theorem evalPrefixF_mono_on {f g : Assignment → Bool} :
    ∀ (p : Prefix) (τ : Assignment), evalPrefixF p τ f →
      (∀ σ, (∀ v, (∀ x ∈ p, x.2 ≠ v) → σ v = τ v) → f σ = true → g σ = true) →
      evalPrefixF p τ g
  | [], τ, h, hfg => hfg τ (fun _ _ => rfl) h
  | (.ex, x) :: p, τ, h, hfg => by
      obtain ⟨b, hb⟩ := h
      refine ⟨b, evalPrefixF_mono_on p _ hb fun σ hσ hf => hfg σ (fun v hv => ?_) hf⟩
      rw [hσ v fun y hy => hv y (List.mem_cons_of_mem _ hy)]
      exact Assignment.set_other _ _ (fun e => hv (.ex, x) List.mem_cons_self e.symm)
  | (.all, x) :: p, τ, h, hfg => by
      intro b
      refine evalPrefixF_mono_on p _ (h b) fun σ hσ hf => hfg σ (fun v hv => ?_) hf
      rw [hσ v fun y hy => hv y (List.mem_cons_of_mem _ hy)]
      exact Assignment.set_other _ _ (fun e => hv (.all, x) List.mem_cons_self e.symm)

/-- The value a list of literals gives a variable (the first one, if there are several). -/
def valOf (νl : List Lit) (u : Nat) : Bool :=
  match νl.find? (fun l => l.1 == u) with
  | some l => l.2
  | none => false

theorem valOf_mem {νl : List Lit} {u : Nat} (h : ∃ b, (u, b) ∈ νl) : (u, valOf νl u) ∈ νl := by
  obtain ⟨b, hb⟩ := h
  unfold valOf
  cases hf : νl.find? (fun l => l.1 == u) with
  | none =>
      have := List.find?_eq_none.mp hf (u, b) hb
      simp at this
  | some l =>
      have hmem := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      obtain ⟨v, c⟩ := l
      simp only at hp
      subst hp
      exact hmem

theorem skolem_aux {f : Assignment → Bool} {νl : List Lit} {y : Nat} :
    ∀ (qs : List Quant) (k : Nat) (τ : Assignment), evalPrefixF (prefixFrom k qs) τ f →
      k ≤ y → qs[y - k]? = some Quant.ex →
      (∀ u, k ≤ u → u < y → qs[u - k]? = some Quant.all → ∃ b, (u, b) ∈ νl) →
      ∃ b, evalPrefixF (prefixFrom k qs) τ (withCopy f νl y b)
  | [], k, τ, _, _, hy, _ => by simp at hy
  | qt :: qs, k, τ, h, hk, hy, hcov => by
      have hrest : ∀ {σ τ' : Assignment},
          (∀ v, (∀ x ∈ prefixFrom (k + 1) qs, x.2 ≠ v) → σ v = τ' v) → σ k = τ' k := by
        intro σ τ' hσ
        refine hσ k fun x hx e => ?_
        have := mem_prefixFrom_ge hx
        vomega
      by_cases hky : k = y
      · subst hky
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hy
        subst hy
        obtain ⟨b, hb⟩ := h
        refine ⟨b, b, evalPrefixF_mono_on _ _ hb fun σ hσ hf => ?_⟩
        have : σ k = b := by rw [hrest hσ]; exact Assignment.set_same _ _ _
        simp [withCopy, hf, this]
      · have hlt : k < y := by omega
        have hy' : qs[y - (k + 1)]? = some Quant.ex := by
          have e : y - k = (y - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ] at hy
          exact hy
        have hcov' : ∀ u, k + 1 ≤ u → u < y → qs[u - (k + 1)]? = some Quant.all →
            ∃ b, (u, b) ∈ νl := by
          intro u hu1 hu2 hq
          refine hcov u (by omega) hu2 ?_
          have e : u - k = (u - (k + 1)) + 1 := by omega
          rw [e, List.getElem?_cons_succ]
          exact hq
        cases qt with
        | ex =>
            obtain ⟨b0, hb0⟩ := h
            obtain ⟨b, hb⟩ := skolem_aux qs (k + 1) _ hb0 (by omega) hy' hcov'
            exact ⟨b, b0, hb⟩
        | all =>
            have hin : ∃ b, (k, b) ∈ νl := hcov k (Nat.le_refl _) hlt (by simp)
            have hmem := valOf_mem hin
            obtain ⟨b, hb⟩ := skolem_aux qs (k + 1) _ (h (valOf νl k)) (by omega) hy' hcov'
            refine ⟨b, fun c => ?_⟩
            by_cases hc : c = valOf νl k
            · subst hc; exact hb
            · refine evalPrefixF_mono_on _ _ (h c) fun σ hσ hf => ?_
              have hσk : σ k = c := by rw [hrest hσ]; exact Assignment.set_same _ _ _
              have hnot : holdsB νl σ = false := by
                cases hh : holdsB νl σ
                · rfl
                · have := holdsB_spec.mp hh _ hmem
                  simp only at this
                  exact absurd (hσk.symm.trans this) hc
              simp [withCopy, hf, hnot]

/-- If `νl` assigns every universal variable before the existential variable `y`, then `y`
has one value in all plays in which `νl` holds. -/
theorem skolem_const {q : Qcir} {f : Assignment → Bool} {νl : List Lit} {y : Nat} {σ₀ : Assignment}
    (hf : evalPrefixF q.pre σ₀ f) (hy1 : 1 ≤ y) (hy : q.quants[y - 1]? = some Quant.ex)
    (hcov : ∀ u, 1 ≤ u → u < y → q.quants[u - 1]? = some Quant.all → ∃ b, (u, b) ∈ νl) :
    ∃ b, evalPrefixF q.pre σ₀ (withCopy f νl y b) := by
  refine skolem_aux q.quants.toList 1 σ₀ hf hy1 (by rw [Array.getElem?_toList]; exact hy) ?_
  intro u hu1 hu2 hq
  exact hcov u hu1 hu2 (by rw [Array.getElem?_toList] at hq; exact hq)

end Qlrup
