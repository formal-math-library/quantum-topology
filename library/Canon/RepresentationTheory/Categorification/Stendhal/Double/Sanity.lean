import Canon.KLR.DoubleViolatedDiagram
import Canon.RepresentationTheory.Categorification.Stendhal.Double
import Canon.Lemmas.RootSystem.SlTwoMatrixDatum

/-!
# Tests for boundaries of double Stendhal diagrams

The moves of planar isotopy preserve the property that a red strand stays at the far left of every
slice of a diagram. The red labels along the bottom and along the top of a stack agree.
-/

namespace Stendhal.DoubleSanity

open KLR KLR.DoubleStendhalDiagram

universe u v w

variable {I : Type u} {C : Matrix I I ℤ} {X : Type v} {Y : Type w} [AddCommGroup X]
  [AddCommGroup Y] {D : C.RootDatum X Y}

/-! ### Red labels -/

/-- A line without strands has no red labels. -/
theorem redLabels_nil : DoubleWord.redLabels ([] : List (Letter D)) = [] :=
  rfl

/-- The label of a red strand at the left of a line is the first red label. -/
theorem redLabels_red (μ : D.dominantWeights) (s : List (Letter D)) :
    DoubleWord.redLabels (red D μ :: s) = μ :: DoubleWord.redLabels s :=
  rfl

/-- A black strand adds no red label. -/
theorem redLabels_black (i : I) (up : Bool) (s : List (Letter D)) :
    DoubleWord.redLabels (black D i up :: s) = DoubleWord.redLabels s :=
  rfl

/-- Red strands do not cross, so the red labels along the bottom of a stack are, in the same
order, those along its top. -/
theorem redLabels_eq_of_isStack {w : List (Piece D)} {s t : List (Letter D)}
    (h : IsStack w s t) : DoubleWord.redLabels t = DoubleWord.redLabels s := by
  induction w generalizing t with
  | nil =>
    have hst : s = t := h
    rw [hst]
  | cons p w ih =>
    obtain ⟨hp, rfl, h'⟩ := h
    rw [← ih h']
    obtain ⟨u, g, v⟩ := p
    have key : g.top.filterMap Sum.getRight? = g.bottom.filterMap Sum.getRight? := by
      rcases g with x | ⟨x, y⟩ | x | x
      · rfl
      · rcases x with x | x <;> rcases y with y | y
        · rfl
        · rfl
        · rfl
        · exact absurd ⟨rfl, rfl⟩ hp
      · rfl
      · rfl
    simp only [DoubleWord.redLabels, Piece.top, Piece.bottom, List.filterMap_append, key]

/-! ### Downward lines -/

/-- A line is downward exactly when each of its black ends has the direction `false`. -/
theorem isDownward_iff (s : List (Letter D)) :
    DoubleWord.IsDownward s ↔ ∀ x : I × Bool, Sum.inl x ∈ s → x.2 = false := by
  constructor
  · rintro h ⟨i, _ | _⟩ hx
    · rfl
    · exact absurd hx (h i)
  · exact fun h i hi => Bool.noConfusion (h (i, true) hi)

/-- A black strand that points downward, beside red strands, gives a downward line. -/
theorem isDownward_red_black_red (μ ν : D.dominantWeights) (i : I) :
    DoubleWord.IsDownward [red D μ, black D i false, red D ν] := by
  rw [isDownward_iff]
  intro x hx
  simp [red, black] at hx
  rw [hx]

/-- A line with a black strand that points upward is not downward. -/
theorem not_isDownward (u v : List (Letter D)) (i : I) :
    ¬ DoubleWord.IsDownward (u ++ black D i true :: v) :=
  fun h => h i (by simp)

/-! ### Violated diagrams -/

/-- The loop with the label `i` on the left of straight strands `v` is a stack. -/
theorem isStack_loop (i : I) (up : Bool) (v : List (Letter D)) :
    IsStack [([], capG D i up, v), ([], cupG D i up, v)] v v := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG]

/-- The line `s` begins with a red strand. -/
def RedFirst (s : List (Letter D)) : Prop :=
  ∃ μ r, s = Sum.inr μ :: r

/-- A line that begins with a red strand still does so with further strands on its right. -/
theorem RedFirst.append {u : List (Letter D)} (h : RedFirst u) (v : List (Letter D)) :
    RedFirst (u ++ v) := by
  obtain ⟨μ, r, rfl⟩ := h
  exact ⟨μ, r ++ v, rfl⟩

/-- If a line begins with a red strand, so does its part on the left of a black end. -/
theorem RedFirst.left {u v : List (Letter D)} {x : I × Bool}
    (h : RedFirst (u ++ Sum.inl x :: v)) : RedFirst u := by
  obtain ⟨μ, r, h⟩ := h
  rcases u with _ | ⟨y, u⟩
  · simp at h
  · obtain ⟨rfl, -⟩ := List.cons.inj h
    exact ⟨μ, u, rfl⟩

/-- In every slice the strands on the left begin with a red one. -/
def AllRedFirst (w : List (Piece D)) : Prop :=
  ∀ p ∈ w, RedFirst p.1

/-- If a red strand is first along the bottom and in every slice, it is first along the top. -/
theorem redFirst_of_isStack {w : List (Piece D)} {s t : List (Letter D)} (h : IsStack w s t)
    (hs : RedFirst s) (hw : AllRedFirst w) : RedFirst t := by
  cases w with
  | nil =>
    have hst : s = t := h
    exact hst ▸ hs
  | cons p w =>
    obtain ⟨-, rfl, -⟩ := h
    simpa [Piece.top] using (hw p List.mem_cons_self).append (p.2.1.top ++ p.2.2)

/-- The slices `a ++ b` are red first when both lists are. -/
theorem allRedFirst_append (a b : List (Piece D)) :
    AllRedFirst (a ++ b) ↔ AllRedFirst a ∧ AllRedFirst b :=
  List.forall_mem_append

/-- Two slices, the left strands of which extend those of a line `u`, are red first
exactly when `u` is, as soon as one of them has `u` itself on the left. -/
theorem allRedFirst_pair (u x y : List (Letter D)) (hxy : x = [] ∨ y = []) (g g' : Gen D)
    (v v' : List (Letter D)) :
    AllRedFirst [(u ++ x, g, v), (u ++ y, g', v')] ↔ RedFirst u := by
  constructor
  · intro h
    rcases hxy with rfl | rfl
    · exact List.append_nil u ▸ h _ List.mem_cons_self
    · exact List.append_nil u ▸ h _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · intro h p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact h.append _

/-- A move of planar isotopy does not change whether a red strand is first in every
slice, when a red strand is first along the bottom. -/
theorem allRedFirst_iff_of_slide {w w' : List (Piece D)} {s t : List (Letter D)}
    (hw : IsStack w s t) (hs : RedFirst s) (h : Slide w w') :
    AllRedFirst w ↔ AllRedFirst w' := by
  obtain ⟨a, b, p, q, hpq, rfl, rfl⟩ := h
  simp only [allRedFirst_append, and_assoc]
  refine and_congr_right fun _ => ?_
  obtain ⟨m₁, hap, hb⟩ := (isStack_append_iff _ _ _ _).1 hw
  obtain ⟨m₂, -, hp⟩ := (isStack_append_iff _ _ _ _).1 hap
  suffices h' : AllRedFirst b → (AllRedFirst p ↔ AllRedFirst q) from and_congr_left h'
  intro hab
  have hm : RedFirst m₁ := redFirst_of_isStack hb hs hab
  rcases hpq with ⟨u, m, v, g, g', rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ | ⟨u, v, i, up, rfl, rfl⟩ |
    ⟨u, v, i, up, c, rfl, rfl⟩ | ⟨u, v, i, up, c, rfl, rfl⟩
  · have h₁ := allRedFirst_pair u [] (g.bottom ++ m) (Or.inl rfl) g g' (m ++ g'.top ++ v) v
    have h₂ := allRedFirst_pair u (g.top ++ m) [] (Or.inr rfl) g' g v (m ++ g'.bottom ++ v)
    simp only [List.append_nil, ← List.append_assoc] at h₁ h₂
    exact h₁.trans h₂.symm
  · obtain ⟨-, -, -, -, h'⟩ := hp
    have hm' : RedFirst (u ++ black D i up :: v) := by
      have e : m₁ = Piece.bottom (u ++ [black D i up], cupG D i (!up), v) := h'
      simpa [e, Piece.bottom, Gen.bottom, cupG] using hm
    have h₁ := allRedFirst_pair u [] [black D i up] (Or.inl rfl) (capG D i up)
      (cupG D i (!up)) (black D i up :: v) v
    simp only [List.append_nil] at h₁
    exact iff_of_true (h₁.2 hm'.left) (by simp [AllRedFirst])
  · obtain ⟨-, -, -, -, h'⟩ := hp
    have hm' : RedFirst (u ++ black D i up :: v) := by
      have e : m₁ = Piece.bottom (u, cupG D i up, black D i up :: v) := h'
      simpa [e, Piece.bottom, Gen.bottom, cupG] using hm
    have h₁ := allRedFirst_pair u [black D i up] [] (Or.inr rfl) (capG D i (!up))
      (cupG D i up) v (black D i up :: v)
    simp only [List.append_nil] at h₁
    exact iff_of_true (h₁.2 hm'.left) (by simp [AllRedFirst])
  · have h₁ := allRedFirst_pair u [] [] (Or.inl rfl) (capG D i up) (dotG D i up) v
      (black D i (!up) :: v)
    have h₂ := allRedFirst_pair u [] [black D i up] (Or.inl rfl) (capG D i up)
      (dotG D i (!up)) v v
    simp only [List.append_nil] at h₁ h₂
    exact h₁.trans h₂.symm
  · have h₁ := allRedFirst_pair u [] [] (Or.inl rfl) (dotG D i up) (cupG D i up)
      (black D i (!up) :: v) v
    have h₂ := allRedFirst_pair u [black D i up] [] (Or.inr rfl) (dotG D i (!up))
      (cupG D i up) v v
    simp only [List.append_nil] at h₁ h₂
    exact h₁.trans h₂.symm
  · have h₁ := allRedFirst_pair u [c] [] (Or.inr rfl) (capG D i up) (crossG (black D i up) c) v
      (black D i (!up) :: v)
    have h₂ := allRedFirst_pair u [] [black D i up] (Or.inl rfl) (capG D i up)
      (crossG c (black D i (!up))) (c :: v) v
    simp only [List.append_nil] at h₁ h₂
    exact h₁.trans h₂.symm
  · have h₁ := allRedFirst_pair u [] [c] (Or.inl rfl) (crossG c (black D i up)) (cupG D i up)
      (black D i (!up) :: v) v
    have h₂ := allRedFirst_pair u [black D i up] [] (Or.inr rfl)
      (crossG (black D i (!up)) c) (cupG D i up) v (c :: v)
    simp only [List.append_nil] at h₁ h₂
    exact h₁.trans h₂.symm

/-- The loop with the label `i` on the right of a red strand is a stack. -/
theorem isStack_loop_right (μ : D.dominantWeights) (i : I) (up : Bool) :
    IsStack [([red D μ], capG D i up, []), ([red D μ], cupG D i up, [])] [red D μ] [red D μ] := by
  simp [IsStack, Piece.top, Piece.bottom, Gen.top, Gen.bottom, Gen.IsValid, capG, cupG]

/-! ### Examples over `SL₂` -/

open Matrix.RootDatum in
/-- A line of `SL₂` with red weights `2` and `1` around a downward black strand. -/
theorem redLabels_slTwo :
    DoubleWord.redLabels [red slTwo (slTwoWeight 2), black slTwo 0 false,
      red slTwo (slTwoWeight 1)] = [slTwoWeight 2, slTwoWeight 1] ∧
    DoubleWord.IsDownward [red slTwo (slTwoWeight 2), black slTwo 0 false,
      red slTwo (slTwoWeight 1)] :=
  ⟨rfl, isDownward_red_black_red _ _ _⟩

open Matrix.RootDatum in
/-- Over `SL₂`, an upward black strand on the right of a red one keeps a line from being
downward. -/
theorem not_isDownward_slTwo :
    ¬ DoubleWord.IsDownward [red slTwo (slTwoWeight 1), black slTwo 0 true] :=
  not_isDownward [_] [] _

end Stendhal.DoubleSanity
