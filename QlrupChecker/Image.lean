/-
# QlrupChecker.Image — gates under an assignment (proved)

For an assignment `α` of variables, the *image* of a variable or gate is a constant or a
literal that has the same value in every play in which `α` holds (`Img.Ok`). The image of a
gate is computed from the images of its inputs (`imgGate`): constants are folded, and what is
left is looked up among the gates of the formula, where the copies made by expansion are
(`QlrupChecker.AddGate`). An image may be unknown; that is never wrong.
-/
import QlrupChecker.Ghost
import QlrupChecker.Copy

namespace Qlrup

open Qbf Qcir

/-- What stands for a variable or gate under an assignment. -/
inductive Img where
  | const (b : Bool)
  | lit (l : Lit)
  | unknown
  deriving DecidableEq, Inhabited

namespace Img

def val (τ : Assignment) : Img → Bool
  | const b => b
  | lit l => litVal τ l
  | unknown => false

def flip : Img → Img
  | const b => const (!b)
  | lit l => lit (negLit l)
  | unknown => unknown

/-- The image of a literal, given the image of its variable. -/
def withPol (im : Img) (pol : Bool) : Img := if pol then im else im.flip

/-- A literal image is over a variable or gate up to `n`. -/
def bounded (n : Nat) : Img → Bool
  | lit l => decide (l.1 ≤ n)
  | _ => true

theorem withPol_eq_unknown {im : Img} {pol : Bool} (h : im.withPol pol = unknown) :
    im = unknown := by
  cases pol <;> cases im <;> simp_all [withPol, flip]

theorem bounded_withPol {im : Img} {pol : Bool} {n : Nat} (h : im.bounded n = true) :
    (im.withPol pol).bounded n = true := by
  cases pol <;> cases im <;> simp_all [withPol, flip, bounded, negLit]

theorem val_withPol {im : Img} (h : im ≠ unknown) (τ : Assignment) (pol : Bool) :
    (im.withPol pol).val τ = (im.val τ == pol) := by
  cases pol
  · cases im with
    | const b => cases b <;> rfl
    | lit l =>
        obtain ⟨v, b⟩ := l
        show (τ v == !b) = ((τ v == b) == false)
        cases b <;> cases τ v <;> rfl
    | unknown => exact absurd rfl h
  · cases im with
    | const b => cases b <;> rfl
    | lit l => show litVal τ l = (litVal τ l == true); cases litVal τ l <;> rfl
    | unknown => exact absurd rfl h

end Img

/-- An assignment of variables. -/
abbrev Alpha := Std.HashMap Nat Bool

/-- The play `σ` agrees with the assignment. -/
def Holds (α : Alpha) (σ : Assignment) : Prop := ∀ v b, α[v]? = some b → σ v = b

/-- `im` is unknown, or it is over the variables and gates of `q` and has the value of `x` in
every play in which `α` holds and that satisfies `R` (what is known of the copies of
variables). -/
def Img.Ok (q : Qcir) (α : Alpha) (R : Assignment → Prop) (x : Nat) (im : Img) : Prop :=
  im = .unknown ∨
    (im.bounded q.maxVar = true ∧
      ∀ σ, R σ → Holds α σ → q.extend σ x = im.val (q.extend σ))

theorem Img.ok_self {q : Qcir} {α : Alpha} {R : Assignment → Prop} {x : Nat}
    (hx : x ≤ q.maxVar) : Img.Ok q α R x (.lit (x, true)) :=
  Or.inr ⟨by simpa [Img.bounded] using hx, fun σ _ _ => by simp [Img.val, litVal]⟩

theorem Img.Ok.mono {q : Qcir} {α : Alpha} {R R' : Assignment → Prop} {x : Nat} {im : Img}
    (h : Img.Ok q α R x im) (hR : ∀ σ, R' σ → R σ) : Img.Ok q α R' x im := by
  rcases h with h | ⟨hb, hval⟩
  · exact Or.inl h
  · exact Or.inr ⟨hb, fun σ hr hσ => hval σ (hR σ hr) hσ⟩

/-- The images of the gates. -/
def ImgsOk (q : Qcir) (α : Alpha) (R : Assignment → Prop) (imgs : Array Img) : Prop :=
  imgs.size ≤ q.gates.size ∧
    ∀ i im, imgs[i]? = some im → Img.Ok q α R (q.numVars + 1 + i) im

/-- The images of the variables that are not assigned. -/
def VImgsOk (q : Qcir) (α : Alpha) (R : Assignment → Prop) (vimgs : Array Img) : Prop :=
  vimgs.size ≤ q.numVars + 1 ∧ ∀ y im, vimgs[y]? = some im → Img.Ok q α R y im

theorem ImgsOk.unknown (q : Qcir) (α : Alpha) (R : Assignment → Prop) {n : Nat}
    (hn : n ≤ q.gates.size) : ImgsOk q α R (Array.replicate n .unknown) := by
  refine ⟨by simpa using hn, fun i im h => ?_⟩
  rw [Array.getElem?_replicate] at h
  split at h
  · cases h; exact Or.inl rfl
  · cases h

theorem VImgsOk.unknown (q : Qcir) (α : Alpha) (R : Assignment → Prop) {n : Nat}
    (hn : n ≤ q.numVars + 1) : VImgsOk q α R (Array.replicate n .unknown) := by
  refine ⟨by simpa using hn, fun i im h => ?_⟩
  rw [Array.getElem?_replicate] at h
  split at h
  · cases h; exact Or.inl rfl
  · cases h

/-- The image of a variable or gate. -/
def imgVar (q : Qcir) (α : Alpha) (vimgs imgs : Array Img) (v : Nat) : Img :=
  if v ≤ q.numVars then
    match α[v]? with
    | some b => .const b
    | none =>
      match vimgs.getD v .unknown with
      | .unknown => .lit (v, true)
      | im => im
  else imgs.getD (v - (q.numVars + 1)) .unknown

theorem imgVar_ok {q : Qcir} {α : Alpha} {R : Assignment → Prop} {vimgs imgs : Array Img}
    (hvimgs : VImgsOk q α R vimgs) (himgs : ImgsOk q α R imgs) {v : Nat}
    (hv : v ≤ q.maxVar) : Img.Ok q α R v (imgVar q α vimgs imgs v) := by
  unfold imgVar
  split
  · rename_i hn
    split
    · rename_i b hb
      exact Or.inr ⟨rfl, fun σ _ hσ => by rw [extend_var q σ hn]; exact hσ v b hb⟩
    · rw [Array.getD_eq_getD_getElem?]
      cases h : vimgs[v]? with
      | none => exact Img.ok_self hv
      | some im =>
          have := hvimgs.2 v im h
          cases im with
          | unknown => exact Img.ok_self hv
          | const b => exact this
          | lit l => exact this
  · rename_i hn
    rw [Array.getD_eq_getD_getElem?]
    cases h : imgs[v - (q.numVars + 1)]? with
    | none => exact Or.inl rfl
    | some im =>
        have := himgs.2 _ im h
        have e : q.numVars + 1 + (v - (q.numVars + 1)) = v := by omega
        rw [e] at this
        simpa using this

/-- The image of a literal. -/
def imgLit (q : Qcir) (α : Alpha) (vimgs imgs : Array Img) (l : Lit) : Img :=
  (imgVar q α vimgs imgs l.1).withPol l.2

theorem imgLit_ok {q : Qcir} {α : Alpha} {R : Assignment → Prop} {vimgs imgs : Array Img}
    (hvimgs : VImgsOk q α R vimgs) (himgs : ImgsOk q α R imgs) {l : Lit}
    (hl : l.1 ≤ q.maxVar) (hu : imgLit q α vimgs imgs l ≠ .unknown) :
    (imgLit q α vimgs imgs l).bounded q.maxVar = true ∧
      ∀ σ, R σ → Holds α σ →
        litVal (q.extend σ) l = (imgLit q α vimgs imgs l).val (q.extend σ) := by
  have hne : imgVar q α vimgs imgs l.1 ≠ .unknown :=
    fun h => hu (by simp [imgLit, h, Img.withPol, Img.flip])
  rcases imgVar_ok hvimgs himgs hl with h | ⟨hb, hval⟩
  · exact absurd h hne
  · refine ⟨Img.bounded_withPol hb, fun σ hR hσ => ?_⟩
    unfold imgLit
    rw [Img.val_withPol hne, ← hval σ hR hσ]
    rfl

/-! ## Folding -/

/-- The result of folding the inputs of a gate. -/
inductive FoldRes where
  | const (b : Bool)
  | lit (l : Lit)
  | defn (c : List Lit)
  | unknown

def litsOf (ims : List Img) : List Lit :=
  ims.filterMap fun im => match im with
    | .lit l => some l
    | _ => none

theorem mem_litsOf {ims : List Img} {l : Lit} : l ∈ litsOf ims ↔ Img.lit l ∈ ims := by
  simp only [litsOf, List.mem_filterMap]
  constructor
  · rintro ⟨im, him, h⟩
    cases im <;> simp at h
    subst h; exact him
  · intro h; exact ⟨_, h, rfl⟩

/-- An order of the literals, for a normal form. -/
def litLe (a b : Lit) : Bool := a.1 < b.1 || (a.1 == b.1 && (!a.2 || b.2))

/-- Folds the images of the inputs of a conjunction (`absorb = false`) or a disjunction
(`absorb = true`). -/
def foldImgs (absorb : Bool) (ims : List Img) : FoldRes :=
  if ims.contains .unknown then .unknown
  else if ims.contains (.const absorb) then .const absorb
  else
    let ls := litsOf ims
    let set : LitSet := Std.HashSet.ofList ls
    if ls.any (fun l => set.contains (negLit l)) then .const absorb
    else
      match set.toList.mergeSort litLe with
      | [] => .const (!absorb)
      | [l] => .lit l
      | c => .defn c

theorem all_congr_set {α : Type} {L L' : List α} {p : α → Bool} (h : ∀ x, x ∈ L ↔ x ∈ L') :
    L.all p = L'.all p := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true]
  exact ⟨fun H x hx => H x ((h x).mpr hx), fun H x hx => H x ((h x).mp hx)⟩

theorem any_congr_set {α : Type} {L L' : List α} {p : α → Bool} (h : ∀ x, x ∈ L ↔ x ∈ L') :
    L.any p = L'.any p := by
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, (h x).mp hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, (h x).mpr hx, hp⟩⟩

theorem all_val_litsOf (τ : Assignment) :
    ∀ (ims : List Img), Img.unknown ∉ ims → Img.const false ∉ ims →
      ims.all (fun im => im.val τ) = (litsOf ims).all (litVal τ)
  | [], _, _ => rfl
  | im :: ims, h1, h2 => by
      have ih := all_val_litsOf τ ims (fun h => h1 (List.mem_cons_of_mem _ h))
        (fun h => h2 (List.mem_cons_of_mem _ h))
      cases im with
      | const b =>
          cases b
          · exact absurd List.mem_cons_self h2
          · have e : litsOf (Img.const true :: ims) = litsOf ims := rfl
            rw [e, List.all_cons, ← ih]; rfl
      | lit l =>
          have e : litsOf (Img.lit l :: ims) = l :: litsOf ims := rfl
          rw [e, List.all_cons, List.all_cons, ← ih]; rfl
      | unknown => exact absurd List.mem_cons_self h1

theorem any_val_litsOf (τ : Assignment) :
    ∀ (ims : List Img), Img.unknown ∉ ims → Img.const true ∉ ims →
      ims.any (fun im => im.val τ) = (litsOf ims).any (litVal τ)
  | [], _, _ => rfl
  | im :: ims, h1, h2 => by
      have ih := any_val_litsOf τ ims (fun h => h1 (List.mem_cons_of_mem _ h))
        (fun h => h2 (List.mem_cons_of_mem _ h))
      cases im with
      | const b =>
          cases b
          · have e : litsOf (Img.const false :: ims) = litsOf ims := rfl
            rw [e, List.any_cons, ← ih]; rfl
          · exact absurd List.mem_cons_self h2
      | lit l =>
          have e : litsOf (Img.lit l :: ims) = l :: litsOf ims := rfl
          rw [e, List.any_cons, List.any_cons, ← ih]; rfl
      | unknown => exact absurd List.mem_cons_self h1

theorem mem_canon {ls : List Lit} {l : Lit} :
    l ∈ (Std.HashSet.ofList ls : LitSet).toList.mergeSort litLe ↔ l ∈ ls := by
  rw [List.mem_mergeSort, Std.HashSet.mem_toList, Std.HashSet.mem_ofList]
  simp

theorem litVal_negLit_eq (τ : Assignment) (l : Lit) : litVal τ (negLit l) = !litVal τ l := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : τ v <;> simp [litVal, negLit, h]

/-- What the result of folding means, for a function `comb` of the values of the inputs. -/
def FoldRes.Means (r : FoldRes) (τ : Assignment) (value : Bool) (all : Bool) : Prop :=
  match r with
  | .const b => value = b
  | .lit l => value = litVal τ l
  | .defn c => value = if all then c.all (litVal τ) else c.any (litVal τ)
  | .unknown => True

theorem foldImgs_and (τ : Assignment) (ims : List Img) :
    (foldImgs false ims).Means τ (ims.all fun im => im.val τ) true := by
  unfold foldImgs
  split
  · trivial
  · rename_i hu
    have hu' : Img.unknown ∉ ims := by simpa using hu
    split
    · rename_i hc
      have hc' : Img.const false ∈ ims := by simpa using hc
      show (ims.all fun im => im.val τ) = false
      rw [List.all_eq_false]
      exact ⟨_, hc', by simp [Img.val]⟩
    · rename_i hc
      have hc' : Img.const false ∉ ims := by simpa using hc
      have hall := all_val_litsOf τ ims hu' hc'
      simp only
      split
      · rename_i hcomp
        obtain ⟨l, hl, hneg⟩ := List.any_eq_true.mp hcomp
        have hneg' : negLit l ∈ litsOf ims := by simpa using hneg
        show (ims.all fun im => im.val τ) = false
        rw [hall, List.all_eq_false]
        cases hv : litVal τ l
        · exact ⟨l, hl, by simp [hv]⟩
        · exact ⟨negLit l, hneg', by simp [litVal_negLit_eq, hv]⟩
      · have hcanon : (litsOf ims).all (litVal τ) =
            ((Std.HashSet.ofList (litsOf ims) : LitSet).toList.mergeSort litLe).all (litVal τ) :=
          all_congr_set fun x => mem_canon.symm
        split
        · rename_i heq
          show (ims.all fun im => im.val τ) = !false
          rw [hall, hcanon, heq]; rfl
        · rename_i l heq
          show (ims.all fun im => im.val τ) = litVal τ l
          rw [hall, hcanon, heq]; simp
        · show (ims.all fun im => im.val τ) = _
          rw [hall, hcanon]; rfl

theorem foldImgs_or (τ : Assignment) (ims : List Img) :
    (foldImgs true ims).Means τ (ims.any fun im => im.val τ) false := by
  unfold foldImgs
  split
  · trivial
  · rename_i hu
    have hu' : Img.unknown ∉ ims := by simpa using hu
    split
    · rename_i hc
      have hc' : Img.const true ∈ ims := by simpa using hc
      show (ims.any fun im => im.val τ) = true
      rw [List.any_eq_true]
      exact ⟨_, hc', by simp [Img.val]⟩
    · rename_i hc
      have hc' : Img.const true ∉ ims := by simpa using hc
      have hany := any_val_litsOf τ ims hu' hc'
      simp only
      split
      · rename_i hcomp
        obtain ⟨l, hl, hneg⟩ := List.any_eq_true.mp hcomp
        have hneg' : negLit l ∈ litsOf ims := by simpa using hneg
        show (ims.any fun im => im.val τ) = true
        rw [hany, List.any_eq_true]
        cases hv : litVal τ l
        · exact ⟨negLit l, hneg', by simp [litVal_negLit_eq, hv]⟩
        · exact ⟨l, hl, hv⟩
      · have hcanon : (litsOf ims).any (litVal τ) =
            ((Std.HashSet.ofList (litsOf ims) : LitSet).toList.mergeSort litLe).any (litVal τ) :=
          any_congr_set fun x => mem_canon.symm
        split
        · rename_i heq
          show (ims.any fun im => im.val τ) = !true
          rw [hany, hcanon, heq]; rfl
        · rename_i l heq
          show (ims.any fun im => im.val τ) = litVal τ l
          rw [hany, hcanon, heq]; simp
        · show (ims.any fun im => im.val τ) = _
          rw [hany, hcanon]; rfl

theorem foldImgs_unknown {absorb : Bool} {ims : List Img} (h : Img.unknown ∈ ims) :
    foldImgs absorb ims = .unknown := by
  unfold foldImgs
  simp [h]

/-! ## The image of a gate -/

/-- The gate `v` of `q` is the conjunction (`isOr = false`) or disjunction of `c`, and `c` is
not empty. -/
def defMatches (q : Qcir) (v : Nat) (isOr : Bool) (c : List Lit) : Bool :=
  !c.isEmpty && decide (q.numVars < v) &&
    match q.gates[v - (q.numVars + 1)]? with
    | some g => (g.kind == (if isOr then GateKind.or else GateKind.and)) && g.inputs == c
    | none => false

/-- Gates by what they are: for a kind and a list of inputs, the number of a gate. The table
is not trusted; `defMatches` is tested for what it returns. -/
abbrev DefTab := Std.HashMap (Bool × List Lit) Nat

def Img.guard (n : Nat) (im : Img) : Img := if im.bounded n then im else .unknown

/-- The image of the gate at index `i`, from the images of its inputs. -/
def imgGate (q : Qcir) (tab : DefTab) (α : Alpha) (vimgs imgs : Array Img) (i : Nat) : Img :=
  match q.gates[i]? with
  | none => .unknown
  | some g =>
    let isOr := g.kind == GateKind.or
    if g.inputs.all (fun l => imgLit q α vimgs imgs l == Img.lit l) then
      .lit (q.numVars + 1 + i, true)
    else
      match foldImgs isOr (g.inputs.map (imgLit q α vimgs imgs)) with
      | .const b => .const b
      | .lit l => (Img.lit l).guard q.maxVar
      | .unknown => .unknown
      | .defn c =>
        match tab[(isOr, c)]? with
        | none => .unknown
        | some v => if defMatches q v isOr c then .lit (v, true) else .unknown

theorem defMatches_spec {q : Qcir} (hwf : q.wf = true) {v : Nat} {isOr : Bool} {c : List Lit}
    (h : defMatches q v isOr c = true) :
    v ≤ q.maxVar ∧ ∀ σ, q.extend σ v =
      if isOr then c.any (litVal (q.extend σ)) else c.all (litVal (q.extend σ)) := by
  simp only [defMatches, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hv⟩, h⟩ := h
  split at h
  · rename_i g hg
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hk, hin⟩ := h
    have hlt : v - (q.numVars + 1) < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
    refine ⟨by simp only [maxVar]; omega, fun σ => ?_⟩
    have hg' : q.gates.toList[v - (q.numVars + 1)]? = some g := by
      rw [Array.getElem?_toList]; exact hg
    have hc := extend_consistent hwf σ _ g hg'
    have e : q.numVars + 1 + (v - (q.numVars + 1)) = v := by omega
    rw [e] at hc
    rw [hc]
    unfold Gate.eval
    rw [hk, hin]
    cases isOr <;> rfl
  · cases h

/-- The value of a gate from the images of its inputs. -/
theorem gate_eval_imgs {q : Qcir} {α : Alpha} {R : Assignment → Prop} {vimgs imgs : Array Img}
    (hvimgs : VImgsOk q α R vimgs) (himgs : ImgsOk q α R imgs)
    {g : Gate} (hin : ∀ l ∈ g.inputs, l.1 ≤ q.maxVar)
    (hu : Img.unknown ∉ g.inputs.map (imgLit q α vimgs imgs)) {σ : Assignment} (hR : R σ)
    (hσ : Holds α σ) :
    g.eval (q.extend σ) =
      match g.kind with
      | .and => (g.inputs.map (imgLit q α vimgs imgs)).all fun im => im.val (q.extend σ)
      | .or => (g.inputs.map (imgLit q α vimgs imgs)).any fun im => im.val (q.extend σ) := by
  have hval : ∀ l ∈ g.inputs,
      litVal (q.extend σ) l = (imgLit q α vimgs imgs l).val (q.extend σ) := by
    intro l hl
    have hne : imgLit q α vimgs imgs l ≠ .unknown := fun h => hu (h ▸ List.mem_map_of_mem hl)
    exact (imgLit_ok hvimgs himgs (hin l hl) hne).2 σ hR hσ
  unfold Gate.eval
  cases g.kind
  · simp only [List.all_map]
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Function.comp]
    exact ⟨fun H l hl => hval l hl ▸ H l hl, fun H l hl => (hval l hl).symm ▸ H l hl⟩
  · simp only [List.any_map]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Function.comp]
    exact ⟨fun ⟨l, hl, H⟩ => ⟨l, hl, hval l hl ▸ H⟩, fun ⟨l, hl, H⟩ => ⟨l, hl, (hval l hl).symm ▸ H⟩⟩

/-- What folding the inputs of the gate at index `i` gives is the value of the gate. -/
theorem fold_gate {q : Qcir} (hwf : q.wf = true) {α : Alpha} {R : Assignment → Prop}
    {vimgs imgs : Array Img} (hvimgs : VImgsOk q α R vimgs) (himgs : ImgsOk q α R imgs)
    {i : Nat} {g : Gate} (hg : q.gates[i]? = some g) {σ : Assignment} (hR : R σ)
    (hσ : Holds α σ) :
    (foldImgs (g.kind == GateKind.or) (g.inputs.map (imgLit q α vimgs imgs))).Means (q.extend σ)
      (q.extend σ (q.numVars + 1 + i)) (g.kind == GateKind.and) := by
  by_cases hu : Img.unknown ∈ g.inputs.map (imgLit q α vimgs imgs)
  · rw [foldImgs_unknown hu]; trivial
  · have hg' : q.gates.toList[i]? = some g := by rw [Array.getElem?_toList]; exact hg
    have hlt : i < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
    have hwfg : gatesWf (q.numVars + 1) q.gates.toList = true := by
      simp only [wf, Bool.and_eq_true] at hwf; exact hwf.1.2
    have hin : ∀ l ∈ g.inputs, l.1 ≤ q.maxVar := fun l hl => by
      have := (gatesWf_get hwfg hg' l hl).2
      simp only [maxVar]
      vomega
    rw [extend_consistent hwf σ i g hg', gate_eval_imgs hvimgs himgs hin hu hR hσ]
    cases hk : g.kind
    · exact foldImgs_and _ _
    · exact foldImgs_or _ _

theorem imgGate_ok {q : Qcir} (hwf : q.wf = true) (tab : DefTab) {α : Alpha}
    {R : Assignment → Prop} {vimgs imgs : Array Img} (hvimgs : VImgsOk q α R vimgs)
    (himgs : ImgsOk q α R imgs) (i : Nat) :
    Img.Ok q α R (q.numVars + 1 + i) (imgGate q tab α vimgs imgs i) := by
  unfold imgGate
  split
  · exact Or.inl rfl
  · rename_i g hg
    have hlt : i < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
    simp only
    split
    · exact Img.ok_self (by simp only [maxVar]; omega)
    · have hfold := fun σ (hR : R σ) (hσ : Holds α σ) => fold_gate hwf hvimgs himgs hg hR hσ
      split
      · rename_i b hres
        refine Or.inr ⟨rfl, fun σ hR hσ => ?_⟩
        have := hfold σ hR hσ
        rw [hres] at this
        exact this
      · rename_i l hres
        unfold Img.guard
        split
        · rename_i hb
          refine Or.inr ⟨hb, fun σ hR hσ => ?_⟩
          have := hfold σ hR hσ
          rw [hres] at this
          exact this
        · exact Or.inl rfl
      · exact Or.inl rfl
      · rename_i c hres
        split
        · exact Or.inl rfl
        · rename_i v _
          split
          · rename_i hm
            obtain ⟨hv, hval⟩ := defMatches_spec hwf hm
            refine Or.inr ⟨by simpa [Img.bounded] using hv, fun σ hR hσ => ?_⟩
            have := hfold σ hR hσ
            rw [hres] at this
            simp only [FoldRes.Means] at this
            rw [this]
            show _ = (q.extend σ v == true)
            rw [hval σ]
            cases hk : g.kind <;> simp
          · exact Or.inl rfl

/-! ## The same for a formula with other constants -/

theorem imgLit_congr {q q' : Qcir} (h : q'.numVars = q.numVars) (α : Alpha)
    (vimgs imgs : Array Img) (l : Lit) : imgLit q' α vimgs imgs l = imgLit q α vimgs imgs l := by
  simp only [imgLit, imgVar, h]

theorem defMatches_congr {q q' : Qcir} {S : Nat → Prop} (h : Sim q q' S) (v : Nat) (isOr : Bool)
    (c : List Lit) : defMatches q' v isOr c = defMatches q v isOr c := by
  unfold defMatches
  rw [h.nv]
  by_cases hs : S (v - (q.numVars + 1))
  · cases c with
    | nil => rfl
    | cons l c =>
        have e1 : (match q'.gates[v - (q.numVars + 1)]? with
            | some g => (g.kind == (if isOr then GateKind.or else GateKind.and)) &&
                g.inputs == l :: c
            | none => false) = false := by
          split
          · rename_i g hg; rw [h.copy' _ g hs hg]; simp
          · rfl
        have e2 : (match q.gates[v - (q.numVars + 1)]? with
            | some g => (g.kind == (if isOr then GateKind.or else GateKind.and)) &&
                g.inputs == l :: c
            | none => false) = false := by
          split
          · rename_i g hg; rw [h.copy _ g hs hg]; simp
          · rfl
        rw [e1, e2]
  · rw [h.same _ hs]

theorem imgGate_congr {q q' : Qcir} {S : Nat → Prop} (h : Sim q q' S) (tab : DefTab) (α : Alpha)
    (vimgs imgs : Array Img) (i : Nat) :
    imgGate q' tab α vimgs imgs i = imgGate q tab α vimgs imgs i := by
  have hl : ∀ l, imgLit q' α vimgs imgs l = imgLit q α vimgs imgs l := imgLit_congr h.nv α vimgs imgs
  have hf : imgLit q' α vimgs imgs = imgLit q α vimgs imgs := funext hl
  by_cases hs : S i
  · unfold imgGate
    cases hg : q.gates[i]? with
    | none =>
        have : q'.gates[i]? = none := by
          rw [Array.getElem?_eq_none_iff] at hg ⊢
          rw [h.size]; exact hg
        rw [this]
    | some g =>
        obtain ⟨g', hg', _⟩ := h.get' hg
        rw [hg']
        simp only [h.copy i g hs hg, h.copy' i g' hs hg', List.all_nil, ite_true, h.nv]
  · unfold imgGate
    rw [h.same i hs]
    simp only [hf, h.nv, h.maxVar, defMatches_congr h]

/-! ## Storing images -/

/-- Stores an image at an index there is. -/
def setImg (imgs : Array Img) (i : Nat) (im : Img) : Array Img := imgs.setIfInBounds i im

theorem ImgsOk.setImg {q : Qcir} {α : Alpha} {R : Assignment → Prop} {imgs : Array Img}
    (h : ImgsOk q α R imgs) {i : Nat} {im : Img} (him : Img.Ok q α R (q.numVars + 1 + i) im) :
    ImgsOk q α R (setImg imgs i im) := by
  refine ⟨by rw [Qlrup.setImg, Array.size_setIfInBounds]; exact h.1, fun j im' hj => ?_⟩
  rw [Qlrup.setImg, Array.getElem?_setIfInBounds] at hj
  split at hj
  · rename_i hij
    subst hij
    split at hj
    · cases hj; exact him
    · cases hj
  · exact h.2 j im' hj

theorem VImgsOk.setImg {q : Qcir} {α : Alpha} {R : Assignment → Prop} {vimgs : Array Img}
    (h : VImgsOk q α R vimgs) {y : Nat} {im : Img} (him : Img.Ok q α R y im) :
    VImgsOk q α R (setImg vimgs y im) := by
  refine ⟨by rw [Qlrup.setImg, Array.size_setIfInBounds]; exact h.1, fun j im' hj => ?_⟩
  rw [Qlrup.setImg, Array.getElem?_setIfInBounds] at hj
  split at hj
  · rename_i hij
    subst hij
    split at hj
    · cases hj; exact him
    · cases hj
  · exact h.2 j im' hj

/-! ## Copies of variables -/

/-- The copies of variables: for a variable and the assignment of the variables before it, the
number of the copy. -/
abbrev CopyTab := Std.HashMap (Nat × List Lit) Nat

/-- The assignment restricted to the variables before `y`. -/
def restr (α : Alpha) (y : Nat) : List Lit :=
  (List.range (y - 1)).filterMap fun i => (α[i + 1]?).map fun b => (i + 1, b)

theorem holds_restr {α : Alpha} {σ : Assignment} (h : Holds α σ) (y : Nat) :
    holdsB (restr α y) σ = true := by
  rw [holdsB_spec]
  intro l hl
  simp only [restr, List.mem_filterMap, List.mem_range, Option.map_eq_some_iff] at hl
  obtain ⟨i, _, b, hb, rfl⟩ := hl
  exact h _ _ hb

/-- What the table says holds in the play: every copy has the value of its variable if the
assignment it was made under holds. -/
def RCopy (q : Qcir) (tab : CopyTab) (σ : Assignment) : Prop :=
  ∀ y νl d, tab[(y, νl)]? = some d → holdsB νl σ = true → σ y = q.extend σ d

/-- The image of a variable that is not assigned: its copy, if there is one. -/
def varImg (q : Qcir) (tab : CopyTab) (α : Alpha) (y : Nat) : Img :=
  match tab[(y, restr α y)]? with
  | some d => (Img.lit (d, true)).guard q.maxVar
  | none => .lit (y, true)

theorem varImg_ok {q : Qcir} {tab : CopyTab} {α : Alpha} {y : Nat} (hy : y ≤ q.numVars) :
    Img.Ok q α (RCopy q tab) y (varImg q tab α y) := by
  unfold varImg
  split
  · rename_i d hd
    unfold Img.guard
    split
    · rename_i hb
      refine Or.inr ⟨hb, fun σ hR hσ => ?_⟩
      rw [extend_var q σ hy, hR y _ d hd (holds_restr hσ y)]
      simp [Img.val, litVal]
    · exact Or.inl rfl
  · exact Img.ok_self (by simp only [maxVar]; omega)

/-! ## Computing the images that are needed

The order in which images are computed does not matter for soundness: whatever is stored is
the image of its gate, given what was stored before. `visit` goes through the gates a gate
depends on, inputs first, with a stack. -/

structure Memo where
  vimgs : Array Img
  imgs : Array Img

def Memo.Ok (q : Qcir) (α : Alpha) (R : Assignment → Prop) (m : Memo) : Prop :=
  VImgsOk q α R m.vimgs ∧ ImgsOk q α R m.imgs

/-- Looks up the copies of the variables among the literals that are not assigned. -/
def ensureVars (q : Qcir) (ctab : CopyTab) (α : Alpha) (ls : List Lit) (vimgs : Array Img) :
    Array Img :=
  ls.foldl (init := vimgs) fun vimgs l =>
    if l.1 ≤ q.numVars && !α.contains l.1 && vimgs.getD l.1 .unknown == .unknown then
      setImg vimgs l.1 (varImg q ctab α l.1)
    else vimgs

theorem varImg_ok' {qc q : Qcir} {S : Nat → Prop} (h : Sim qc q S) {tab : CopyTab} {α : Alpha}
    {R : Assignment → Prop} (hR : ∀ σ, R σ → RCopy q tab σ) {y : Nat} (hy : y ≤ q.numVars) :
    Img.Ok q α R y (varImg qc tab α y) := by
  have e : varImg qc tab α y = varImg q tab α y := by simp only [varImg, h.maxVar]
  rw [e]
  exact (varImg_ok hy).mono hR

theorem ensureVars_ok {qc q : Qcir} {S : Nat → Prop} (h : Sim qc q S) {ctab : CopyTab}
    {α : Alpha} {R : Assignment → Prop} (hR : ∀ σ, R σ → RCopy q ctab σ) :
    ∀ (ls : List Lit) {vimgs : Array Img}, VImgsOk q α R vimgs →
      VImgsOk q α R (ensureVars qc ctab α ls vimgs)
  | [], _, hv => hv
  | l :: ls, vimgs, hv => by
      simp only [ensureVars, List.foldl_cons]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        exact ensureVars_ok h hR ls (hv.setImg (varImg_ok' h hR (by rw [h.nv]; exact hc.1.1)))
      · exact ensureVars_ok h hR ls hv

/-- The gate at index `i` does not depend on a variable of the mask. -/
def untouched (cones : Cones) (amask : Nat) (i : Nat) : Bool := cones.mask i &&& amask == 0

def visit (q : Qcir) (cones : Cones) (amask : Nat) (tab : DefTab) (ctab : CopyTab) (α : Alpha) :
    Nat → List Nat → Memo → Memo
  | 0, _, m => m
  | _ + 1, [], m => m
  | fuel + 1, i :: rest, m =>
    if m.imgs.getD i .unknown != .unknown then visit q cones amask tab ctab α fuel rest m
    else
      match q.gates[i]? with
      | none => visit q cones amask tab ctab α fuel rest m
      | some g =>
        if untouched cones amask i then
          visit q cones amask tab ctab α fuel rest
            { m with imgs := setImg m.imgs i (.lit (q.numVars + 1 + i, true)) }
        else
          let pending := g.inputs.filterMap fun l =>
            if q.numVars < l.1 && m.imgs.getD (l.1 - (q.numVars + 1)) .unknown == .unknown then
              some (l.1 - (q.numVars + 1))
            else none
          if pending.isEmpty then
            let vimgs := ensureVars q ctab α g.inputs m.vimgs
            let im := imgGate q tab α vimgs m.imgs i
            if im == .unknown then { m with vimgs := vimgs }
            else
              visit q cones amask tab ctab α fuel rest
                { vimgs := vimgs, imgs := setImg m.imgs i im }
          else visit q cones amask tab ctab α fuel (pending ++ i :: rest) m

/-- The images are computed with the formula `qc` of the checker and are right for the ghost
`q`. -/
theorem visit_ok {qc q : Qcir} {S : Nat → Prop} (h : Sim qc q S) (hwf : q.wf = true)
    {cones : Cones} {amask : Nat} {tab : DefTab} {ctab : CopyTab} {α : Alpha}
    {R : Assignment → Prop} (hR : ∀ σ, R σ → RCopy q ctab σ) :
    ∀ (fuel : Nat) (stack : List Nat) {m : Memo}, m.Ok q α R →
      (visit qc cones amask tab ctab α fuel stack m).Ok q α R
  | 0, _, _, hm => hm
  | _ + 1, [], _, hm => hm
  | fuel + 1, i :: rest, m, hm => by
      unfold visit
      split
      · exact visit_ok h hwf hR fuel rest hm
      · split
        · exact visit_ok h hwf hR fuel rest hm
        · rename_i g hg
          have hlt : i < q.gates.size := by
            rw [h.size]; exact (Array.getElem?_eq_some_iff.mp hg).1
          split
          · refine visit_ok h hwf hR fuel rest ⟨hm.1, hm.2.setImg ?_⟩
            rw [← h.nv]
            exact Img.ok_self (by simp only [maxVar]; omega)
          · simp only
            split
            · have hv := ensureVars_ok h hR g.inputs hm.1
              split
              · exact ⟨hv, hm.2⟩
              · refine visit_ok h hwf hR fuel rest ⟨hv, hm.2.setImg ?_⟩
                rw [← imgGate_congr h]
                exact imgGate_ok hwf tab hv hm.2 i
            · exact visit_ok h hwf hR fuel _ hm

theorem Memo.Ok.mono {q : Qcir} {α : Alpha} {R R' : Assignment → Prop} {m : Memo}
    (h : m.Ok q α R) (hR : ∀ σ, R' σ → R σ) : m.Ok q α R' :=
  ⟨⟨h.1.1, fun y im hy => (h.1.2 y im hy).mono hR⟩, ⟨h.2.1, fun i im hi => (h.2.2 i im hi).mono hR⟩⟩

/-! ## One more gate -/

theorem Img.Ok.addGate {q : Qcir} {α : Alpha} {R R' : Assignment → Prop} {x : Nat} {im : Img}
    (g : Gate) (h : Img.Ok q α R x im) (hx : x ≤ q.maxVar) (hR : ∀ σ, R' σ → R σ) :
    Img.Ok (q.addGate g) α R' x im := by
  rcases h with h | ⟨hb, hval⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, fun σ hr hσ => ?_⟩
    · cases im with
      | const b => rfl
      | lit l =>
          simp only [Img.bounded, decide_eq_true_eq, addGate_maxVar] at hb ⊢
          vomega
      | unknown => rfl
    · rw [addGate_extend_ne q g σ (by omega), hval σ (hR σ hr) hσ]
      cases im with
      | const b => rfl
      | lit l =>
          simp only [Img.bounded, decide_eq_true_eq] at hb
          simp only [Img.val, litVal]
          rw [addGate_extend_ne q g σ (by vomega)]
      | unknown => rfl

/-- The images with one more gate, whose image is not known yet. -/
theorem Memo.Ok.addGate {q : Qcir} {α : Alpha} {R R' : Assignment → Prop} {m : Memo} (g : Gate)
    (h : m.Ok q α R) (hR : ∀ σ, R' σ → R σ) :
    Memo.Ok (q.addGate g) α R' { m with imgs := m.imgs.push .unknown } := by
  refine ⟨⟨h.1.1, fun y im hy => ?_⟩, ⟨?_, fun i im hi => ?_⟩⟩
  · have hlt : y < m.vimgs.size := (Array.getElem?_eq_some_iff.mp hy).1
    have := h.1.1
    exact (h.1.2 y im hy).addGate g (by simp only [maxVar]; omega) hR
  · simp only [Qcir.addGate, Array.size_push]; have := h.2.1; omega
  · simp only [Array.getElem?_push] at hi
    split at hi
    · cases hi; exact Or.inl rfl
    · have hlt : i < m.imgs.size := (Array.getElem?_eq_some_iff.mp hi).1
      have := h.2.1
      exact (h.2.2 i im hi).addGate g (by simp only [maxVar, addGate_numVars]; omega) hR

end Qlrup
