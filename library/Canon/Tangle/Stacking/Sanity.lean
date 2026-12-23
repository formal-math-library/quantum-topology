/-
Tests for the product of tangles by stacking.
-/
import Canon.Tangle.Stacking
import Canon.Tangle.Product.Sanity

/-!
# Tests for the product of tangles by stacking

The conditions of the definition are read off a product: the boxes, the matching end points, the
image as a union, and the restrictions of the product to the parts of its box below and above the
level where the two tangles meet.  Vertical strands, two half circles that close up to a circle
and two half twists are stacked; pairs of tangles whose end points or directions do not match have
no product, and the order of the factors matters.  The product is unique as an oriented tangle,
associative, and compatible with isotopy, so that it gives a product of isotopy classes, defined
exactly when the words of signs match.
-/

namespace TangleB

open Set

/-! ### The conditions of the definition -/

/-- Stacking is the relation `TangleB.IsProduct`. -/
theorem isStacking_iff_isProduct {a₁ c₁ a₂ c₂ m n : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (T : TangleB m n) : T₁.IsStacking T₂ T ↔ T₁.IsProduct T₂ T :=
  Iff.rfl

/-- The boxes of the two factors have the same width, and the box of a product has this width and
the sum of the two heights. -/
theorem isStacking_box {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) :
    T₁.width = T₂.width ∧ T.width = T₁.width ∧ T.height = T₁.height + T₂.height :=
  ⟨h.1, IsProduct.width_left h, IsProduct.height_eq h⟩

/-- The bottom of the upper factor, moved up by the height of the lower factor, is the top of the
lower factor: the end points are the same, with the same directions. -/
theorem isStacking_ends {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    ((x, 0, 0), v) ∈ T₁.orientedCarrier ↔ ((x, 0, T₂.height), v) ∈ T₂.orientedCarrier :=
  IsProduct.ends_iff h x v

/-- On the face where the two boxes meet, the upper factor moved up and the lower factor have the
same points with the same directions: all their points at that height, which are end points on
the line `y = 0`, so the bottom of the upper factor moved up is the top of the lower factor. -/
theorem isStacking_face {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) {p v : ℝ × ℝ × ℝ} (hz : p.2.2 = T₂.height) :
    ((p - (0, 0, T₂.height), v) ∈ T₁.orientedCarrier ↔ (p, v) ∈ T₂.orientedCarrier) ∧
      ((p, v) ∈ T₂.orientedCarrier → p.2.1 = 0 ∧ ∃ i, p = T₂.arc i 0 ∨ p = T₂.arc i 1) := by
  obtain ⟨x, y, z⟩ := p
  simp only at hz
  subst hz
  have key : ((x, y, T₂.height), v) ∈ T₂.orientedCarrier →
      y = 0 ∧ ∃ i, (x, y, T₂.height) = T₂.arc i 0 ∨ (x, y, T₂.height) = T₂.arc i 1 := by
    intro h₂
    obtain ⟨i, t, ht, e, -⟩ := (T₂.mem_orientedCarrier_face_iff (Or.inr rfl)).1 h₂
    rcases ht with rfl | rfl
    · exact ⟨by simpa [e] using (T₂.arc_zero_mem i).2.2.1, i, Or.inl e.symm⟩
    · exact ⟨by simpa [e] using (T₂.arc_one_mem i).2.2.1, i, Or.inr e.symm⟩
  refine ⟨⟨fun h₁ => ?_, fun h₂ => ?_⟩, key⟩
  · have e0 : ((x, y, T₂.height) - (0, 0, T₂.height) : ℝ × ℝ × ℝ) = (x, y, 0) := by simp
    rw [e0] at h₁
    obtain ⟨i, t, ht, e, -⟩ := (T₁.mem_orientedCarrier_face_iff (Or.inl rfl)).1 h₁
    have hy : y = 0 := by
      rcases ht with rfl | rfl
      · simpa [e] using (T₁.arc_zero_mem i).2.2.1
      · simpa [e] using (T₁.arc_one_mem i).2.2.1
    subst hy
    exact (IsProduct.ends_iff h x v).1 h₁
  · obtain ⟨rfl, -⟩ := key h₂
    have e0 : ((x, 0, T₂.height) - (0, 0, T₂.height) : ℝ × ℝ × ℝ) = (x, 0, 0) := by
      ext <;> simp
    rw [e0]
    exact (IsProduct.ends_iff h x v).2 h₂

/-- The image of a product is the union of the image of the lower factor and of the image of the
upper factor moved up by the height of the lower one. -/
theorem isStacking_carrier {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) :
    T.carrier = T₂.carrier ∪ (fun p : ℝ × ℝ × ℝ => p + (0, 0, T₂.height)) '' T₁.carrier :=
  isProduct_carrier h

/-- Below the height of the lower factor a product is the lower factor: the points of the product
there, with their directions, are those of the lower factor. -/
theorem isStacking_below {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) {p v : ℝ × ℝ × ℝ} (hp : p.2.2 < T₂.height) :
    (p, v) ∈ T.orientedCarrier ↔ (p, v) ∈ T₂.orientedCarrier := by
  rw [IsProduct.mem_orientedCarrier_iff h]
  refine ⟨fun hq => hq.resolve_right fun h₁ => ?_, Or.inl⟩
  have hz := (snd_snd_mem_Icc_of_mem_orientedCarrier T₁ h₁).1
  have e : (p - (0, 0, T₂.height)).2.2 = p.2.2 - T₂.height := rfl
  rw [show ((p - (0, 0, T₂.height), v) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)).1.2.2 =
    p.2.2 - T₂.height from e] at hz
  linarith

/-- Above the height of the lower factor a product is the upper factor moved up by that height:
the points of the product there, with their directions, are those of the upper factor moved
up. -/
theorem isStacking_above {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) {p v : ℝ × ℝ × ℝ} (hp : T₂.height < p.2.2) :
    (p, v) ∈ T.orientedCarrier ↔ (p - (0, 0, T₂.height), v) ∈ T₁.orientedCarrier := by
  rw [IsProduct.mem_orientedCarrier_iff h]
  refine ⟨fun hq => hq.resolve_left fun h₂ => ?_, Or.inr⟩
  have hz := (snd_snd_mem_Icc_of_mem_orientedCarrier T₂ h₂).2
  have e : ((p, v) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)).1.2.2 = p.2.2 := rfl
  rw [e] at hz
  linarith

/-- At a point of the product the directions of the two factors agree: two directions over the
same point, one from the lower factor and one from the upper factor moved up, differ by a positive
factor. -/
theorem isStacking_direction_unique {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T : TangleB m n} (h : T₁.IsStacking T₂ T) {p v v' : ℝ × ℝ × ℝ}
    (hv : (p, v) ∈ T₂.orientedCarrier)
    (hv' : (p - (0, 0, T₂.height), v') ∈ T₁.orientedCarrier) : ∃ k : ℝ, 0 < k ∧ v' = k • v :=
  isProduct_direction_unique h hv hv'

/-- The end points of a product on its bottom line are those of its lower factor, and its end
points on its top line are those of its upper factor, with the same directions. -/
theorem isStacking_bottom_top {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} (h : T₁.IsStacking T₂ T) (x : ℝ) (v : ℝ × ℝ × ℝ) :
    (((x, 0, 0), v) ∈ T.orientedCarrier ↔ ((x, 0, 0), v) ∈ T₂.orientedCarrier) ∧
      (((x, 0, T.height), v) ∈ T.orientedCarrier ↔
        ((x, 0, T₁.height), v) ∈ T₁.orientedCarrier) :=
  ⟨isProduct_bottom_iff h x v, isProduct_top_iff h x v⟩

/-! ### Examples -/

/-- A vertical strand run downwards, on top of a vertical strand run downwards over the same
point, is the vertical strand of the total height run downwards. -/
theorem exists_isStacking_strand (w h₁ h₂ a : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂) (ha : 0 < a)
    (haw : a < w) :
    ∃ T₁ T₂ T : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (a, 0, h₂ * (1 - t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧ ∀ t, T.arc 0 t = (a, 0, (h₁ + h₂) * (1 - t))) ∧
      T₁.IsStacking T₂ T :=
  exists_isProduct_strand w h₁ h₂ a hh₁ hh₂ ha haw

/-- Stacking joins arcs into closed curves: the upper half circle run from right to left, on top
of the lower half circle run from left to right with the same centre line and radius, is the
round circle about the point where the two boxes meet, run in the direction of the two half
circles. -/
theorem exists_isStacking_halfCircles (w h₁ h₂ x r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh₁ : r < h₁) (hrh₂ : r < h₂) :
    ∃ (T₁ T₂ : TangleB 1 0) (T : TangleB 0 1),
      (T₁.width = w ∧ T₁.height = h₁ ∧
        ∀ t, T₁.arc 0 t = (x + r * Real.cos (Real.pi * t), 0, r * Real.sin (Real.pi * t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧
        ∀ t, T₂.arc 0 t =
          (x - r * Real.cos (Real.pi * t), 0, h₂ - r * Real.sin (Real.pi * t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧
        ∀ t, T.circle 0 t =
          (x + r * Real.cos (2 * Real.pi * t), 0, h₂ + r * Real.sin (2 * Real.pi * t))) ∧
      T₁.IsStacking T₂ T :=
  exists_isProduct_halfCircles w h₁ h₂ x r hr hx hxw hrh₁ hrh₂

/-- Two strands that exchange their places by a half turn about the vertical axis between them,
on top of the same half turn, are the two strands that make a full turn about that axis. -/
theorem exists_isStacking_halfTwists (h : ℝ) (hh : 0 < h) :
    ∃ T₁ T : TangleB 2 0,
      (T₁.width = 1 ∧ T₁.height = h ∧ ∀ t,
        T₁.arc 0 t = (1 / 2 - 1 / 4 * Real.cos (Real.pi * t),
          -(1 / 4 * Real.sin (Real.pi * t)), h * (1 - t)) ∧
        T₁.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (Real.pi * t),
          1 / 4 * Real.sin (Real.pi * t), h * (1 - t))) ∧
      (T.width = 1 ∧ T.height = h + h ∧ ∀ t,
        T.arc 0 t = (1 / 2 - 1 / 4 * Real.cos (2 * Real.pi * t),
          -(1 / 4 * Real.sin (2 * Real.pi * t)), (h + h) * (1 - t)) ∧
        T.arc 1 t = (1 / 2 + 1 / 4 * Real.cos (2 * Real.pi * t),
          1 / 4 * Real.sin (2 * Real.pi * t), (h + h) * (1 - t))) ∧
      T₁.IsStacking T₁ T :=
  exists_isProduct_halfTwists h hh

/-! ### Pairs of tangles without a product -/

/-- Two vertical strands standing over different points have no product: the bottom of the upper
one is not the top of the lower one. -/
theorem exists_not_isStacking_strand_of_ne {w h₁ h₂ a b : ℝ} (hab : a ≠ b) (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (ha : 0 < a) (haw : a < w) (hb : 0 < b) (hbw : b < w) :
    ∃ T₁ T₂ : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (b, 0, h₂ * (1 - t))) ∧
      ∀ (m n : ℕ) (T : TangleB m n), ¬ T₁.IsStacking T₂ T :=
  exists_not_isProduct_strand_of_ne hab hh₁ hh₂ ha haw hb hbw

/-- A vertical strand run downwards and a vertical strand run upwards over the same point have
no product: their directions at the common end point are opposite. -/
theorem exists_not_isStacking_strand_of_direction {w h₁ h₂ a : ℝ} (hh₁ : 0 < h₁)
    (hh₂ : 0 < h₂) (ha : 0 < a) (haw : a < w) :
    ∃ T₁ T₂ : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (a, 0, h₂ * t)) ∧
      ∀ (m n : ℕ) (T : TangleB m n), ¬ T₁.IsStacking T₂ T :=
  exists_not_isProduct_strand_of_direction hh₁ hh₂ ha haw

/-- The vertical strand of the total height run upwards is not a product of two vertical strands
run downwards: a product carries the orientations of its factors. -/
theorem exists_not_isStacking_strand_reversed (w h₁ h₂ a : ℝ) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (ha : 0 < a) (haw : a < w) :
    ∃ T₁ T₂ T : TangleB 1 0,
      (T₁.width = w ∧ T₁.height = h₁ ∧ ∀ t, T₁.arc 0 t = (a, 0, h₁ * (1 - t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧ ∀ t, T₂.arc 0 t = (a, 0, h₂ * (1 - t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧ ∀ t, T.arc 0 t = (a, 0, (h₁ + h₂) * t)) ∧
      ¬ T₁.IsStacking T₂ T :=
  exists_not_isProduct_strand_reversed w h₁ h₂ a hh₁ hh₂ ha haw

/-- The order of the factors matters: the round circle, which is the product of the upper half
circle on top of the lower half circle, is not a product of the lower half circle on top of the
upper one. -/
theorem exists_not_isStacking_halfCircles_swap (w h₁ h₂ x r : ℝ) (hr : 0 < r) (hx : r < x)
    (hxw : x + r < w) (hrh₁ : r < h₁) (hrh₂ : r < h₂) :
    ∃ (T₁ T₂ : TangleB 1 0) (T : TangleB 0 1),
      (T₁.width = w ∧ T₁.height = h₁ ∧
        ∀ t, T₁.arc 0 t = (x + r * Real.cos (Real.pi * t), 0, r * Real.sin (Real.pi * t))) ∧
      (T₂.width = w ∧ T₂.height = h₂ ∧
        ∀ t, T₂.arc 0 t =
          (x - r * Real.cos (Real.pi * t), 0, h₂ - r * Real.sin (Real.pi * t))) ∧
      (T.width = w ∧ T.height = h₁ + h₂ ∧
        ∀ t, T.circle 0 t =
          (x + r * Real.cos (2 * Real.pi * t), 0, h₂ + r * Real.sin (2 * Real.pi * t))) ∧
      ¬ T₂.IsStacking T₁ T :=
  exists_not_isProduct_halfCircles_swap w h₁ h₂ x r hr hx hxw hrh₁ hrh₂

/-! ### Uniqueness and associativity -/

/-- Two products of the same two tangles have the same box and the same oriented image. -/
theorem isStacking_unique {a₁ c₁ a₂ c₂ m n m' n' : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T : TangleB m n} {T' : TangleB m' n'} (h : T₁.IsStacking T₂ T) (h' : T₁.IsStacking T₂ T') :
    T.width = T'.width ∧ T.height = T'.height ∧ T.orientedCarrier = T'.orientedCarrier :=
  isProduct_unique h h'

/-- Two products of the same two tangles with the same numbers of arcs and of closed curves are
reparametrisations of each other: as an oriented tangle, the product is unique. -/
theorem isStacking_isReparam {a₁ c₁ a₂ c₂ m n : ℕ} {T₁ : TangleB a₁ c₁} {T₂ : TangleB a₂ c₂}
    {T T' : TangleB m n} (h : T₁.IsStacking T₂ T) (h' : T₁.IsStacking T₂ T') : T.IsReparam T' :=
  isProduct_isReparam h h'

/-- Stacking is associative. -/
theorem isStacking_assoc {a₁ c₁ a₂ c₂ a₃ c₃ a₁₂ c₁₂ a₂₃ c₂₃ m n : ℕ} {T₁ : TangleB a₁ c₁}
    {T₂ : TangleB a₂ c₂} {T₃ : TangleB a₃ c₃} {T₁₂ : TangleB a₁₂ c₁₂} {T₂₃ : TangleB a₂₃ c₂₃}
    {T : TangleB m n} (h₁₂ : T₁.IsStacking T₂ T₁₂) (h₂₃ : T₂.IsStacking T₃ T₂₃) :
    T₁₂.IsStacking T₃ T ↔ T₁.IsStacking T₂₃ T :=
  isProduct_assoc h₁₂ h₂₃

/-! ### Isotopy classes -/

/-- The product of two classes is defined exactly when the words match: for any two tangles,
there are a tangle isotopic to the first and a tangle isotopic to the second that have a product
if and only if the word of signs on the bottom line of the first is the word of signs on the top
line of the second. -/
theorem exists_isotopic_isStacking_iff {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁)
    (T₂ : TangleB a₂ c₂) :
    (∃ (S₁ : TangleB a₁ c₁) (S₂ : TangleB a₂ c₂) (m n : ℕ) (T : TangleB m n),
      T₁.IsotopicB S₁ ∧ T₂.IsotopicB S₂ ∧ S₁.IsStacking S₂ T) ↔ T₁.botWord = T₂.topWord :=
  exists_isotopic_isProduct_iff T₁ T₂

/-- The product class is unique: if `S₁` is fixed-end isotopic to `S₁'` and `S₂` to `S₂'`, every
product of `S₁` and `S₂` is fixed-end isotopic to every product of `S₁'` and `S₂'` with the same
numbers of components. -/
theorem isStacking_fixedEndIsotopic {a₁ c₁ a₂ c₂ m n : ℕ} {S₁ S₁' : TangleB a₁ c₁}
    {S₂ S₂' : TangleB a₂ c₂} {T T' : TangleB m n}
    (i₁ : S₁.FixedEndIsotopic S₁') (i₂ : S₂.FixedEndIsotopic S₂')
    (hT : S₁.IsStacking S₂ T) (hT' : S₁'.IsStacking S₂' T') : T.FixedEndIsotopic T' :=
  isProduct_fixedEndIsotopic i₁ i₂ hT hT'

/-- The parallel strands are units: every product of a tangle with parallel strands under it,
and every product of parallel strands with a tangle under them, is isotopic to that tangle. -/
theorem isStacking_strands_isotopic {a c : ℕ} (T P : TangleB a c) (w : List Bool) :
    (T.IsStacking (strands w) P → P.IsotopicB T) ∧
      ((strands w).IsStacking T P → P.IsotopicB T) :=
  isProduct_strands_isotopic T P w

end TangleB
