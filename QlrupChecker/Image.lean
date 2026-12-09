/-
# QlrupChecker.Image — gates under an assignment (proved)

For an assignment `α` of variables, the *image* of a variable or gate is a constant or a
literal that has the same value in every play in which `α` holds (`Img.Ok`). The image of a
gate is computed from the images of its inputs (`imgGate`): constants are folded, and what is
left is looked up among the gates of the formula, where the copies made by expansion are
(`QlrupChecker.AddGate`). An image may be unknown; that is never wrong.
-/
import QlrupChecker.AddGate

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
every play in which `α` holds. -/
def Img.Ok (q : Qcir) (α : Alpha) (x : Nat) (im : Img) : Prop :=
  im = .unknown ∨
    (im.bounded q.maxVar = true ∧ ∀ σ, Holds α σ → q.extend σ x = im.val (q.extend σ))

/-- The images of the first gates. -/
def ImgsOk (q : Qcir) (α : Alpha) (imgs : Array Img) : Prop :=
  imgs.size ≤ q.gates.size ∧
    ∀ i im, imgs[i]? = some im → Img.Ok q α (q.numVars + 1 + i) im

theorem ImgsOk.empty (q : Qcir) (α : Alpha) : ImgsOk q α #[] :=
  ⟨Nat.zero_le _, fun i im h => by simp at h⟩

/-- The image of a variable or gate. -/
def imgVar (q : Qcir) (α : Alpha) (imgs : Array Img) (v : Nat) : Img :=
  if v ≤ q.numVars then
    match α[v]? with
    | some b => .const b
    | none => .lit (v, true)
  else imgs.getD (v - (q.numVars + 1)) .unknown

theorem imgVar_ok {q : Qcir} {α : Alpha} {imgs : Array Img} (himgs : ImgsOk q α imgs) {v : Nat}
    (hv : v ≤ q.maxVar) : Img.Ok q α v (imgVar q α imgs v) := by
  unfold imgVar
  split
  · rename_i hn
    split
    · rename_i b hb
      exact Or.inr ⟨rfl, fun σ hσ => by rw [extend_var q σ hn]; exact hσ v b hb⟩
    · exact Or.inr ⟨by simpa [Img.bounded] using hv, fun σ _ => by simp [Img.val, litVal]⟩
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
def imgLit (q : Qcir) (α : Alpha) (imgs : Array Img) (l : Lit) : Img :=
  (imgVar q α imgs l.1).withPol l.2

theorem imgLit_ok {q : Qcir} {α : Alpha} {imgs : Array Img} (himgs : ImgsOk q α imgs) {l : Lit}
    (hl : l.1 ≤ q.maxVar) (hu : imgLit q α imgs l ≠ .unknown) :
    (imgLit q α imgs l).bounded q.maxVar = true ∧
      ∀ σ, Holds α σ → litVal (q.extend σ) l = (imgLit q α imgs l).val (q.extend σ) := by
  have hne : imgVar q α imgs l.1 ≠ .unknown := fun h => hu (by simp [imgLit, h, Img.withPol, Img.flip])
  rcases imgVar_ok himgs hl with h | ⟨hb, hval⟩
  · exact absurd h hne
  · refine ⟨Img.bounded_withPol hb, fun σ hσ => ?_⟩
    unfold imgLit
    rw [Img.val_withPol hne, ← hval σ hσ]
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

/-- The gate `v` of `q` is the conjunction (`isOr = false`) or disjunction of `c`. -/
def defMatches (q : Qcir) (v : Nat) (isOr : Bool) (c : List Lit) : Bool :=
  decide (q.numVars < v) &&
    match q.gates[v - (q.numVars + 1)]? with
    | some g => (g.kind == (if isOr then GateKind.or else GateKind.and)) && g.inputs == c
    | none => false

/-- Gates by what they are: for a kind and a list of inputs, the number of a gate. The table
is not trusted; `defMatches` is tested for what it returns. -/
abbrev DefTab := Std.HashMap (Bool × List Lit) Nat

def Img.guard (n : Nat) (im : Img) : Img := if im.bounded n then im else .unknown

/-- The image of the gate at index `i`, from the images of the gates before it. -/
def imgGate (q : Qcir) (tab : DefTab) (α : Alpha) (imgs : Array Img) (i : Nat) : Img :=
  match q.gates[i]? with
  | none => .unknown
  | some g =>
    let isOr := g.kind == GateKind.or
    if g.inputs.all (fun l => imgLit q α imgs l == Img.lit l) then .lit (q.numVars + 1 + i, true)
    else
      match foldImgs isOr (g.inputs.map (imgLit q α imgs)) with
      | .const b => .const b
      | .lit l => (Img.lit l).guard q.maxVar
      | .unknown => .unknown
      | .defn c =>
        match tab[(isOr, c)]? with
        | none => .unknown
        | some v => if defMatches q v isOr c then .lit (v, true) else .unknown

theorem Img.ok_self {q : Qcir} {α : Alpha} {x : Nat} (hx : x ≤ q.maxVar) :
    Img.Ok q α x (.lit (x, true)) :=
  Or.inr ⟨by simpa [Img.bounded] using hx, fun σ _ => by simp [Img.val, litVal]⟩

theorem defMatches_spec {q : Qcir} (hwf : q.wf = true) {v : Nat} {isOr : Bool} {c : List Lit}
    (h : defMatches q v isOr c = true) :
    v ≤ q.maxVar ∧ ∀ σ, q.extend σ v =
      if isOr then c.any (litVal (q.extend σ)) else c.all (litVal (q.extend σ)) := by
  simp only [defMatches, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hv, h⟩ := h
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
theorem gate_eval_imgs {q : Qcir} {α : Alpha} {imgs : Array Img} (himgs : ImgsOk q α imgs)
    {g : Gate} (hin : ∀ l ∈ g.inputs, l.1 ≤ q.maxVar)
    (hu : Img.unknown ∉ g.inputs.map (imgLit q α imgs)) {σ : Assignment} (hσ : Holds α σ) :
    g.eval (q.extend σ) =
      match g.kind with
      | .and => (g.inputs.map (imgLit q α imgs)).all fun im => im.val (q.extend σ)
      | .or => (g.inputs.map (imgLit q α imgs)).any fun im => im.val (q.extend σ) := by
  have hval : ∀ l ∈ g.inputs,
      litVal (q.extend σ) l = (imgLit q α imgs l).val (q.extend σ) := by
    intro l hl
    have hne : imgLit q α imgs l ≠ .unknown := fun h => hu (h ▸ List.mem_map_of_mem hl)
    exact (imgLit_ok himgs (hin l hl) hne).2 σ hσ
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
theorem fold_gate {q : Qcir} (hwf : q.wf = true) {α : Alpha} {imgs : Array Img}
    (himgs : ImgsOk q α imgs) {i : Nat} {g : Gate} (hg : q.gates[i]? = some g)
    {σ : Assignment} (hσ : Holds α σ) :
    (foldImgs (g.kind == GateKind.or) (g.inputs.map (imgLit q α imgs))).Means (q.extend σ)
      (q.extend σ (q.numVars + 1 + i)) (g.kind == GateKind.and) := by
  by_cases hu : Img.unknown ∈ g.inputs.map (imgLit q α imgs)
  · rw [foldImgs_unknown hu]; trivial
  · have hg' : q.gates.toList[i]? = some g := by rw [Array.getElem?_toList]; exact hg
    have hlt : i < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
    have hwfg : gatesWf (q.numVars + 1) q.gates.toList = true := by
      simp only [wf, Bool.and_eq_true] at hwf; exact hwf.1.2
    have hin : ∀ l ∈ g.inputs, l.1 ≤ q.maxVar := fun l hl => by
      have := (gatesWf_get hwfg hg' l hl).2
      simp only [maxVar]
      vomega
    rw [extend_consistent hwf σ i g hg', gate_eval_imgs himgs hin hu hσ]
    cases hk : g.kind
    · exact foldImgs_and _ _
    · exact foldImgs_or _ _

theorem imgGate_ok {q : Qcir} (hwf : q.wf = true) (tab : DefTab) {α : Alpha} {imgs : Array Img}
    (himgs : ImgsOk q α imgs) (i : Nat) :
    Img.Ok q α (q.numVars + 1 + i) (imgGate q tab α imgs i) := by
  unfold imgGate
  split
  · exact Or.inl rfl
  · rename_i g hg
    have hlt : i < q.gates.size := (Array.getElem?_eq_some_iff.mp hg).1
    simp only
    split
    · exact Img.ok_self (by simp only [maxVar]; omega)
    · have hfold := fun σ (hσ : Holds α σ) => fold_gate hwf himgs hg hσ
      split
      · rename_i b hres
        refine Or.inr ⟨rfl, fun σ hσ => ?_⟩
        have := hfold σ hσ
        rw [hres] at this
        exact this
      · rename_i l hres
        unfold Img.guard
        split
        · rename_i hb
          refine Or.inr ⟨hb, fun σ hσ => ?_⟩
          have := hfold σ hσ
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
            refine Or.inr ⟨by simpa [Img.bounded] using hv, fun σ hσ => ?_⟩
            have := hfold σ hσ
            rw [hres] at this
            simp only [FoldRes.Means] at this
            rw [this]
            show _ = (q.extend σ v == true)
            rw [hval σ]
            cases hk : g.kind <;> simp
          · exact Or.inl rfl

/-! ## The images of the gates in order -/

/-- Stores the image of the gate at index `i`, which is at most the number of images. -/
def setImg (imgs : Array Img) (i : Nat) (im : Img) : Array Img :=
  if i < imgs.size then imgs.setIfInBounds i im else if i = imgs.size then imgs.push im else imgs

theorem ImgsOk.setImg {q : Qcir} {α : Alpha} {imgs : Array Img} (h : ImgsOk q α imgs) {i : Nat}
    {im : Img} (hi : i < q.gates.size) (him : Img.Ok q α (q.numVars + 1 + i) im) :
    ImgsOk q α (setImg imgs i im) := by
  unfold Qlrup.setImg
  split
  · refine ⟨by rw [Array.size_setIfInBounds]; exact h.1, fun j im' hj => ?_⟩
    rw [Array.getElem?_setIfInBounds] at hj
    split at hj
    · rename_i hij
      subst hij
      cases hj; exact him
    · exact h.2 j im' hj
  · split
    · rename_i hlt heq
      refine ⟨by rw [Array.size_push]; omega, fun j im' hj => ?_⟩
      rw [Array.getElem?_push] at hj
      split at hj
      · rename_i hj'
        cases hj
        rw [hj', ← heq]; exact him
      · exact h.2 j im' hj
    · exact h

/-- Computes the images of the gates at the indices `i, ..., i + k - 1`. -/
def fillImgs (q : Qcir) (tab : DefTab) (α : Alpha) : Nat → Nat → Array Img → Array Img
  | 0, _, imgs => imgs
  | k + 1, i, imgs =>
    if i < q.gates.size then
      fillImgs q tab α k (i + 1) (setImg imgs i (imgGate q tab α imgs i))
    else imgs

theorem fillImgs_ok {q : Qcir} (hwf : q.wf = true) (tab : DefTab) {α : Alpha} :
    ∀ (k i : Nat) {imgs : Array Img}, ImgsOk q α imgs → ImgsOk q α (fillImgs q tab α k i imgs)
  | 0, _, _, h => h
  | k + 1, i, imgs, h => by
      unfold fillImgs
      split
      · rename_i hi
        exact fillImgs_ok hwf tab k (i + 1) (h.setImg hi (imgGate_ok hwf tab h i))
      · exact h

/-! ## One more gate -/

theorem Img.Ok.addGate {q : Qcir} {α : Alpha} {x : Nat} {im : Img} (g : Gate)
    (h : Img.Ok q α x im) (hx : x ≤ q.maxVar) : Img.Ok (q.addGate g) α x im := by
  rcases h with h | ⟨hb, hval⟩
  · exact Or.inl h
  · refine Or.inr ⟨?_, fun σ hσ => ?_⟩
    · cases im with
      | const b => rfl
      | lit l =>
          simp only [Img.bounded, decide_eq_true_eq, addGate_maxVar] at hb ⊢
          vomega
      | unknown => rfl
    · rw [addGate_extend_ne q g σ (by omega), hval σ hσ]
      cases im with
      | const b => rfl
      | lit l =>
          simp only [Img.bounded, decide_eq_true_eq] at hb
          simp only [Img.val, litVal]
          rw [addGate_extend_ne q g σ (by vomega)]
      | unknown => rfl

theorem ImgsOk.addGate {q : Qcir} {α : Alpha} {imgs : Array Img} (g : Gate)
    (h : ImgsOk q α imgs) : ImgsOk (q.addGate g) α imgs := by
  refine ⟨by simp only [Qcir.addGate, Array.size_push]; have := h.1; omega, fun i im hi => ?_⟩
  have hlt : i < imgs.size := (Array.getElem?_eq_some_iff.mp hi).1
  have := h.1
  exact (h.2 i im hi).addGate g (by simp only [maxVar]; omega)

end Qlrup
