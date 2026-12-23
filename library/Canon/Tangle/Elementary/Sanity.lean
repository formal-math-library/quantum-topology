/-
Tests of the elementary tangles: the points, velocities and images of parallel strands; the end
points of the crossings, the point where their two arcs pass each other and which arc is in
front there; the feet and the turning point of the cap and of the cup; the words of signs of all
of them; pairs of them that are not the same oriented tangle; the fact that a strand, a
crossing, a cap and a cup are each isotopic to every tangle that fits the same description, so
that the curves chosen to draw them do not matter; the sign of the crossings and their isotopy
classes; and products and tensor products: strands side by side, strands on top of strands, the
identity law of the strands for the product with an arbitrary tangle, the unit law of the
empty tangle for the tensor product, the generators of the braid groups, a crossing on top of
the opposite crossing, the braid relation between the crossings of three strands, the curl of
a crossing closed by a cap and a cup, the zigzag relations between the cap, the cup and a
vertical strand, the slide of a cap past a crossing, and the unknot as a cap on top of a cup.
-/
import Canon.Tangle.Elementary
import Canon.Tangle.Isotopy
import Canon.Lemmas.Tangle.BraidRelation
import Canon.Lemmas.Tangle.CapCupCircle
import Canon.Lemmas.Tangle.CapSlide
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.Examples
import Canon.Lemmas.Tangle.FramedRound
import Canon.Lemmas.Tangle.IdentityLaw
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.Mirror
import Canon.Lemmas.Tangle.MonotoneArc
import Canon.Lemmas.Tangle.ProductUnit
import Canon.Lemmas.Tangle.TensorUnit
import Canon.Lemmas.Tangle.Zigzag

namespace TangleB.ElementarySanity

open Set

/-! ### Parallel strands -/

/-- The strand of the word `+` starts at the point over `x = 1/2` of the top line. -/
theorem strands_plus_arc_zero :
    (strands [true]).arc ⟨0, Nat.one_pos⟩ 0 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  simp [strands, Curve.strand]

/-- The strand of the word `+` ends at the point over `x = 1/2` of the bottom line. -/
theorem strands_plus_arc_one :
    (strands [true]).arc ⟨0, Nat.one_pos⟩ 1 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  simp [strands, Curve.strand]

/-- The strand of the word `-` starts on the bottom line. -/
theorem strands_minus_arc_zero :
    (strands [false]).arc ⟨0, Nat.one_pos⟩ 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  simp [strands, Curve.strand]

/-- In the word `+ -` the second strand stands over `x = 3/2` and starts on the bottom line. -/
theorem strands_plus_minus_arc_zero :
    (strands [true, false]).arc ⟨1, Nat.one_lt_two⟩ 0 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  simp [strands, Curve.strand]
  norm_num

/-- Each strand is a vertical segment over the point `x = 1/2 + i`, run downwards from the
height `1` for the letter `true` and upwards from the height `0` for the letter `false`. -/
theorem strands_arc (w : List Bool) (i : Fin w.length) (t : ℝ) :
    (strands w).arc i t = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if w.get i then 1 - t else t) :=
  TangleB.strands_arc w i t

/-- The strands are run at unit speed, downwards for the letter `true` and upwards for `false`. -/
theorem strands_deriv (w : List Bool) (i : Fin w.length) (t : ℝ) :
    deriv ((strands w).arc i) t = ((0 : ℝ), (0 : ℝ), if w.get i then (-1 : ℝ) else 1) := by
  change deriv (Curve.strand _ 1 (w.get i)) t = _
  rw [Curve.deriv_strand]

/-- The image of the parallel strands: the vertical segments of height `1` in the plane `y = 0`
over the points `x = 1/2, 3/2, …`, one for each letter. -/
theorem strands_carrier (w : List Bool) :
    (strands w).carrier =
      {p | (∃ i : Fin w.length, p.1 = (1 / 2 + (i : ℕ) : ℝ)) ∧ p.2.1 = 0 ∧
        p.2.2 ∈ Icc (0 : ℝ) 1} := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hp
      obtain ⟨t, ht, rfl⟩ := hi
      rw [TangleB.strands_arc]
      refine ⟨⟨i, rfl⟩, rfl, ?_⟩
      cases w.get i
      · simpa using ht
      · exact ⟨by simpa using ht.2, by simpa using ht.1⟩
    · obtain ⟨j, -⟩ := mem_iUnion.1 hp
      exact j.elim0
  · rintro ⟨⟨i, hi⟩, hy, hz⟩
    refine Or.inl (mem_iUnion.2 ⟨i, ?_⟩)
    cases hw : w.get i
    · refine ⟨p.2.2, hz, ?_⟩
      rw [TangleB.strands_arc, hw]
      exact Prod.ext hi.symm (Prod.ext hy.symm rfl)
    · refine ⟨1 - p.2.2, ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
      rw [TangleB.strands_arc, hw]
      exact Prod.ext hi.symm (Prod.ext hy.symm (by simp))

/-- The empty word gives the empty tangle. -/
theorem strands_nil_carrier : (strands []).carrier = ∅ := by
  rw [strands_carrier]
  ext p
  refine ⟨fun h => ?_, fun h => h.elim⟩
  obtain ⟨⟨i, -⟩, -⟩ := h
  exact i.elim0

/-- The word of the parallel strands on the top line is the given word. -/
theorem strands_topWord (w : List Bool) : (strands w).topWord = w :=
  TangleB.strands_topWord w

/-- The word of the parallel strands on the bottom line is the given word. -/
theorem strands_botWord (w : List Bool) : (strands w).botWord = w :=
  TangleB.strands_botWord w

/-- The strand directed downwards cannot be deformed into the strand directed upwards, even if
the end points are allowed to move. -/
theorem strands_plus_not_freeEndIsotopic_minus :
    ¬ (strands [true]).FreeEndIsotopic (strands [false]) := by
  intro h
  have := h.topWord_eq
  rw [TangleB.strands_topWord, TangleB.strands_topWord] at this
  simp at this

/-- Words are put side by side: for non-empty words `u` and `v`, the strands of `u ++ v` are a
tensor product of the strands of `u`, on the left, and the strands of `v`, on the right. -/
theorem strands_isTensor (u v : List Bool) (hu : u ≠ []) (hv : v ≠ []) :
    (strands u).IsTensor (strands v) (strands (u ++ v)) :=
  isTensor_strands u v hu hv

/-- The strands of a word behave as an identity under the product: some product of `strands w`
on top of `strands w` is isotopic to `strands w`. -/
theorem strands_isProduct_self (w : List Bool) :
    ∃ T : TangleB w.length 0, (strands w).IsProduct (strands w) T ∧ T.IsotopicB (strands w) :=
  exists_isProduct_strands_isotopic w

/-- **The identity law.** The parallel strands are identities for the product of tangles:
whenever an arbitrary tangle `T`, with any arcs and closed curves, is put on top of parallel
strands, or parallel strands are put on top of `T`, the product is isotopic to `T`. -/
theorem strands_isProduct_isotopic {a c : ℕ} (T P : TangleB a c) (w : List Bool) :
    (T.IsProduct (strands w) P → P.IsotopicB T) ∧ ((strands w).IsProduct T P → P.IsotopicB T) :=
  ⟨fun h => h.isotopic_of_strands_right, fun h => h.isotopic_of_strands_left⟩

/-- The identity law is not vacuous for the crossings: a crossing with both strands directed
upwards can be put on top of two upward strands, and two upward strands can be put on top of
the crossing; every such product is isotopic to the crossing. -/
theorem crossing_isProduct_strands_isotopic (pos : Bool) :
    (∃ P : TangleB 2 0, (crossing pos true true).IsProduct (strands [false, false]) P) ∧
    (∃ P : TangleB 2 0, (strands [false, false]).IsProduct (crossing pos true true) P) ∧
    ∀ P : TangleB 2 0, (crossing pos true true).IsProduct (strands [false, false]) P ∨
      (strands [false, false]).IsProduct (crossing pos true true) P →
      P.IsotopicB (crossing pos true true) :=
  ⟨exists_isProduct_crossing_strands pos, exists_isProduct_strands_crossing pos, fun _ h =>
    h.elim (fun h => h.isotopic_of_strands_right) fun h => h.isotopic_of_strands_left⟩

/-- The identity law is not vacuous for a general tangle either: a tangle with no arc tangent
to the top or bottom face at an end point is isotopic to a tangle `S` that has a product with
the parallel strands of its word of signs on the bottom line, put under it, and this product
is isotopic to the tangle. -/
theorem strands_botWord_isProduct_unit {a c : ℕ} (T : TangleB a c)
    (ht : ∀ i, (deriv (T.arc i) 0).2.2 ≠ 0 ∧ (deriv (T.arc i) 1).2.2 ≠ 0) :
    ∃ S P : TangleB a c, T.IsotopicB S ∧ S.IsProduct (strands T.botWord) P ∧ P.IsotopicB T :=
  exists_isProduct_strands_isotopic_of_transversal T ht

/-- The empty tangle `strands []`, the strands of the empty word, is a unit of the tensor
product of tangles, up to isotopy: it can be placed on either side of every tangle `T` of
height `1`, the height of its own box, and every such tensor product is isotopic to `T`. -/
theorem strands_nil_isTensor_isotopic {a c : ℕ} (T : TangleB a c) (hT : T.height = 1) :
    (∃ P : TangleB a c, (strands []).IsTensor T P) ∧
    (∃ P : TangleB a c, T.IsTensor (strands []) P) ∧
    ∀ P : TangleB a c, (strands []).IsTensor T P ∨ T.IsTensor (strands []) P → P.IsotopicB T :=
  ⟨exists_isTensor_strands_nil_left T hT, exists_isTensor_strands_nil_right T hT, fun _ h =>
    h.elim (fun h => h.isotopic_of_strands_nil_left) fun h => h.isotopic_of_strands_nil_right⟩

/-- The curve chosen for a vertical strand does not matter, nor do its box and the place of its
foot. Every tangle of one arc that joins the two faces of its box, starting on the top face for
`down = true` and on the bottom face otherwise, and whose `x`-coordinate never decreases along
the arc, is isotopic with free ends to the strand with the same direction. -/
theorem strands_singleton_unique (T : TangleB 1 0) (down : Bool)
    (hx : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (deriv (T.arc 0) t).1)
    (h0 : (T.arc 0 0).2.2 = if down then T.height else 0)
    (h1 : (T.arc 0 1).2.2 = if down then 0 else T.height) :
    T.FreeEndIsotopic (strands [down]) :=
  freeEndIsotopic_strands_of_monotone T down (Or.inl rfl) (fun t ht => by simpa using hx t ht)
    h0 h1

/-! ### Crossings -/

/-- Arc `0` of a crossing, directed upwards, starts at the lower left end point. -/
theorem crossing_arc_zero_zero (pos up₁ : Bool) :
    (crossing pos true up₁).arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  change Curve.directed true (Curve.crossArc (1 / 2) 1 (crossSign pos)) 0 = _
  simp [Curve.directed, Curve.crossArc_zero]

/-- Arc `0` of a crossing, directed upwards, ends at the upper right end point. -/
theorem crossing_arc_zero_one (pos up₁ : Bool) :
    (crossing pos true up₁).arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  change Curve.directed true (Curve.crossArc (1 / 2) 1 (crossSign pos)) 1 = _
  simp [Curve.directed, Curve.crossArc_one]
  norm_num

/-- Arc `1` of a crossing, directed upwards, starts at the lower right end point. -/
theorem crossing_arc_one_zero (pos up₀ : Bool) :
    (crossing pos up₀ true).arc 1 0 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  change Curve.directed true (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) 0 = _
  simp [Curve.directed, Curve.crossArc_zero]

/-- Arc `1` of a crossing, directed upwards, ends at the upper left end point. -/
theorem crossing_arc_one_one (pos up₀ : Bool) :
    (crossing pos up₀ true).arc 1 1 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  change Curve.directed true (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) 1 = _
  simp [Curve.directed, Curve.crossArc_one]
  norm_num

/-- Arc `0` of a crossing, directed downwards, starts at the upper right end point: the flag
`up₀` reverses arc `0` and the flag `up₁` does not. -/
theorem crossing_arc_zero_zero_down (pos : Bool) :
    (crossing pos false true).arc 0 0 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  change Curve.directed false (Curve.crossArc (1 / 2) 1 (crossSign pos)) 0 = _
  simp [Curve.directed, Curve.crossArc_one]
  norm_num

/-- In `X₊` arc `0` passes the middle height over `x = 1` on the side of the viewer. -/
theorem crossing_pos_arc_zero_half (up₀ up₁ : Bool) :
    (crossing true up₀ up₁).arc 0 (1 / 2) = ((1 : ℝ), (-(1 / 4) : ℝ), (1 / 2 : ℝ)) := by
  change Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign true)) (1 / 2) = _
  rw [Curve.directed_half, Curve.crossArc_half]
  norm_num [crossSign]

/-- In `X₊` arc `1` passes the middle height over the same point `x = 1`, behind arc `0`. -/
theorem crossing_pos_arc_one_half (up₀ up₁ : Bool) :
    (crossing true up₀ up₁).arc 1 (1 / 2) = ((1 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) := by
  change Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign true)) (1 / 2) = _
  rw [Curve.directed_half, Curve.crossArc_half]
  norm_num [crossSign]

/-- In `X₋` arc `0` passes the middle height over `x = 1` behind arc `1`. -/
theorem crossing_neg_arc_zero_half (up₀ up₁ : Bool) :
    (crossing false up₀ up₁).arc 0 (1 / 2) = ((1 : ℝ), (1 / 4 : ℝ), (1 / 2 : ℝ)) := by
  change Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign false)) (1 / 2) = _
  rw [Curve.directed_half, Curve.crossArc_half]
  norm_num [crossSign]

/-- In `X₋` arc `1` passes the middle height over `x = 1` on the side of the viewer. -/
theorem crossing_neg_arc_one_half (up₀ up₁ : Bool) :
    (crossing false up₀ up₁).arc 1 (1 / 2) = ((1 : ℝ), (-(1 / 4) : ℝ), (1 / 2 : ℝ)) := by
  change Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign false)) (1 / 2) = _
  rw [Curve.directed_half, Curve.crossArc_half]
  norm_num [crossSign]

/-- The projections of the two arcs of a crossing to the plane of `x` and `z` meet only at the
middle parameter of both: the diagram of a crossing has exactly one double point. -/
theorem crossing_projection_eq (pos up₀ up₁ : Bool) (s t : ℝ)
    (hx : ((crossing pos up₀ up₁).arc 0 s).1 = ((crossing pos up₀ up₁).arc 1 t).1)
    (hz : ((crossing pos up₀ up₁).arc 0 s).2.2 = ((crossing pos up₀ up₁).arc 1 t).2.2) :
    s = 1 / 2 ∧ t = 1 / 2 := by
  change (Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) s).1 =
    (Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) t).1 at hx
  change (Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign pos)) s).2.2 =
    (Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign pos)) t).2.2 at hz
  simp only [Curve.directed, Curve.crossArc] at hx hz
  rw [← hz] at hx
  have h : Curve.smoothStep (if up₀ = true then s else 1 - s) = 1 / 2 := by linarith
  rw [Curve.smoothStep_eq_half_iff] at h
  rw [h] at hz
  cases up₀ <;> cases up₁ <;> simp only [Bool.false_eq_true, if_false, if_true] at h hz <;>
    constructor <;> linarith

/-- In `X₊` arc `0` never passes behind the plane `y = 0` and arc `1` never passes in front of
it. -/
theorem crossing_pos_sides (up₀ up₁ : Bool) (t : ℝ) :
    ((crossing true up₀ up₁).arc 0 t).2.1 ≤ 0 ∧ 0 ≤ ((crossing true up₀ up₁).arc 1 t).2.1 := by
  change (Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign true)) t).2.1 ≤ 0 ∧
    0 ≤ (Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign true)) t).2.1
  simp only [Curve.directed, Curve.crossArc, crossSign, if_true]
  constructor
  · have := Curve.smoothStep_mul_one_sub_nonneg (if up₀ = true then t else 1 - t)
    linarith
  · have := Curve.smoothStep_mul_one_sub_nonneg (if up₁ = true then t else 1 - t)
    linarith

/-- With both arcs directed upwards, `X₊` is the right-handed crossing: at the double point of
the diagram the velocity of the front arc followed by the velocity of the back arc is a
positively oriented pair of vectors of the plane of `x` and `z`. -/
theorem crossing_pos_rightHanded :
    0 < (deriv ((crossing true true true).arc 0) (1 / 2)).1 *
          (deriv ((crossing true true true).arc 1) (1 / 2)).2.2 -
        (deriv ((crossing true true true).arc 0) (1 / 2)).2.2 *
          (deriv ((crossing true true true).arc 1) (1 / 2)).1 := by
  have h0 : deriv ((crossing true true true).arc 0) (1 / 2) = (6 * 1, 0, 1) :=
    (Curve.crossArc_hasDerivAt_half (1 / 2) 1 (crossSign true)).deriv
  have h1 : deriv ((crossing true true true).arc 1) (1 / 2) = (6 * (-1), 0, 1) :=
    (Curve.crossArc_hasDerivAt_half (3 / 2) (-1) (-crossSign true)).deriv
  rw [h0, h1]
  norm_num

/-- With both arcs directed upwards, `X₋` is the left-handed crossing: there arc `1` is in
front, and the velocity of arc `1` followed by that of arc `0` is a negatively oriented pair. -/
theorem crossing_neg_leftHanded :
    (deriv ((crossing false true true).arc 1) (1 / 2)).1 *
          (deriv ((crossing false true true).arc 0) (1 / 2)).2.2 -
        (deriv ((crossing false true true).arc 1) (1 / 2)).2.2 *
          (deriv ((crossing false true true).arc 0) (1 / 2)).1 < 0 := by
  have h0 : deriv ((crossing false true true).arc 0) (1 / 2) = (6 * 1, 0, 1) :=
    (Curve.crossArc_hasDerivAt_half (1 / 2) 1 (crossSign false)).deriv
  have h1 : deriv ((crossing false true true).arc 1) (1 / 2) = (6 * (-1), 0, 1) :=
    (Curve.crossArc_hasDerivAt_half (3 / 2) (-1) (-crossSign false)).deriv
  rw [h0, h1]
  norm_num

/-- Up to the height `1/3` arc `0` of a crossing is the vertical segment over its foot, run at
unit speed. -/
theorem crossing_arc_zero_collar (pos up₁ : Bool) {t : ℝ} (ht : t ≤ 1 / 3) :
    (crossing pos true up₁).arc 0 t = ((1 / 2 : ℝ), (0 : ℝ), t) :=
  Curve.crossArc_of_le _ _ _ ht

/-- The word of a crossing on the bottom line: the sign `+` under an arc directed downwards. -/
theorem crossing_botWord (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).botWord = [!up₀, !up₁] :=
  TangleB.crossing_botWord pos up₀ up₁

/-- The word of a crossing on the top line: the two arcs have exchanged their places. -/
theorem crossing_topWord (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).topWord = [!up₁, !up₀] :=
  TangleB.crossing_topWord pos up₀ up₁

/-- Reversing one arc of a crossing gives a tangle that cannot be deformed into the crossing,
even if the end points are allowed to move. -/
theorem crossing_not_freeEndIsotopic_reverse (pos pos' up₁ : Bool) :
    ¬ (crossing pos true up₁).FreeEndIsotopic (crossing pos' false up₁) := by
  intro h
  have := h.botWord_eq
  rw [TangleB.crossing_botWord, TangleB.crossing_botWord] at this
  simp at this

/-- `X₊` and `X₋` are different oriented tangles: one is not a reparametrisation of the
other. -/
theorem crossing_pos_not_isReparam_neg (up₀ up₁ : Bool) :
    ¬ (crossing true up₀ up₁).IsReparam (crossing false up₀ up₁) := by
  intro h
  have hc := h.carrier_eq
  have hmem : (crossing true up₀ up₁).arc 0 (if up₀ then 5 / 12 else 7 / 12) ∈
      (crossing true up₀ up₁).carrier := by
    refine Or.inl (mem_iUnion.2 ⟨0, mem_image_of_mem _ ?_⟩)
    cases up₀ <;> constructor <;> norm_num
  rw [hc] at hmem
  have hpt : (crossing true up₀ up₁).arc 0 (if up₀ then 5 / 12 else 7 / 12) =
      Curve.crossArc (1 / 2) 1 (crossSign true) (5 / 12) := by
    change Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign true)) _ = _
    cases up₀
    · simp [Curve.directed]
      norm_num
    · simp [Curve.directed]
  rw [hpt] at hmem
  have hpos := Curve.smoothStep_mul_one_sub_pos (t := 5 / 12) (by norm_num) (by norm_num)
  have hlt := Curve.smoothStep_lt_half (t := 5 / 12) (by norm_num)
  rcases hmem with hmem | hmem
  · obtain ⟨i, t, -, ht⟩ := by simpa only [mem_iUnion, mem_image] using hmem
    revert ht
    fin_cases i
    · change Curve.directed up₀ (Curve.crossArc (1 / 2) 1 (crossSign false)) t = _ → False
      intro ht
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ht
      have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) ht
      simp only [Curve.directed, Curve.crossArc, crossSign] at hz hy
      rw [hz] at hy
      norm_num at hy
      linarith
    · change Curve.directed up₁ (Curve.crossArc (3 / 2) (-1) (-crossSign false)) t = _ → False
      intro ht
      have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) ht
      have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) ht
      simp only [Curve.directed, Curve.crossArc] at hz hx
      rw [hz] at hx
      linarith
  · obtain ⟨j, -⟩ := by simpa only [mem_iUnion] using hmem
    exact j.elim0

/-- The flag `up₀` only chooses the direction in which arc `0` is run. -/
theorem crossing_arc_zero_directed (pos up₀ up₁ : Bool) (t : ℝ) :
    (crossing pos up₀ up₁).arc 0 t =
      (crossing pos true true).arc 0 (if up₀ then t else 1 - t) :=
  rfl

/-- The flag `up₁` only chooses the direction in which arc `1` is run. -/
theorem crossing_arc_one_directed (pos up₀ up₁ : Bool) (t : ℝ) :
    (crossing pos up₀ up₁).arc 1 t =
      (crossing pos true true).arc 1 (if up₁ then t else 1 - t) :=
  rfl

/-- A crossing cannot be deformed into two parallel strands, whatever their directions, even if
the end points are allowed to move. -/
theorem crossing_not_freeEndIsotopic_strands (pos up₀ up₁ a b : Bool) :
    ¬ (crossing pos up₀ up₁).FreeEndIsotopic (strands [a, b]) :=
  TangleB.crossing_not_freeEndIsotopic_strands pos up₀ up₁ a b

/-- The curves chosen for `X₊` do not matter. Every tangle of two arcs in the box of width `2`
and height `1` whose arcs are parametrised by the height, of which arc `0` joins the lower left
end point to the upper right one and arc `1` the lower right end point to the upper left one,
and of which arc `0` is nowhere behind arc `1`, is fixed-end isotopic to `X₊` with both arcs
directed upwards. -/
theorem crossing_pos_unique (T : TangleB 2 0) (hw : T.width = 2) (hh : T.height = 1)
    (h00 : T.arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (h01 : T.arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)))
    (h10 : T.arc 1 0 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (h11 : T.arc 1 1 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)))
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc 0 t).2.1 ≤ (T.arc 1 t).2.1) :
    T.FixedEndIsotopic (crossing true true true) := by
  refine fixedEndIsotopic_crossing true T hw hh h00 h01 h10 h11 hz fun t ht => ?_
  have := hy t ht
  simp only [crossSign, if_true]
  linarith

/-- The curves chosen for `X₋` do not matter: the same with arc `0` nowhere in front of
arc `1`. -/
theorem crossing_neg_unique (T : TangleB 2 0) (hw : T.width = 2) (hh : T.height = 1)
    (h00 : T.arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (h01 : T.arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)))
    (h10 : T.arc 1 0 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (h11 : T.arc 1 1 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)))
    (hz : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, (T.arc i t).2.2 = t)
    (hy : ∀ t ∈ Icc (0 : ℝ) 1, (T.arc 1 t).2.1 ≤ (T.arc 0 t).2.1) :
    T.FixedEndIsotopic (crossing false true true) := by
  refine fixedEndIsotopic_crossing false T hw hh h00 h01 h10 h11 hz fun t ht => ?_
  have := hy t ht
  simp only [crossSign, Bool.false_eq_true, if_false]
  linarith

/-- The sign of the crossings agrees with the sign of crossings of diagrams: the double point
`(1, 1/2)` of the diagram of a crossing is a positive crossing exactly for `X₊` with both arcs
directed the same way and for `X₋` with the two arcs directed opposite ways. -/
theorem crossing_isPositiveCrossing_iff (pos up₀ up₁ : Bool) :
    (crossing pos up₀ up₁).IsPositiveCrossing ((1 : ℝ), (1 / 2 : ℝ)) ↔
      (pos = true ↔ up₀ = up₁) :=
  isPositiveCrossing_crossing_iff pos up₀ up₁

/-- The eight crossings are pairwise different up to isotopy, even if the end points are allowed
to move. Two of them with different directions have different words on the bottom line; `X₊`
and `X₋` with the same directions are told apart by the linking number of their two arcs, closed
up outside the box. -/
theorem crossing_freeEndIsotopic_iff (pos up₀ up₁ pos' up₀' up₁' : Bool) :
    (crossing pos up₀ up₁).FreeEndIsotopic (crossing pos' up₀' up₁') ↔
      pos = pos' ∧ up₀ = up₀' ∧ up₁ = up₁' := by
  constructor
  · intro h
    have hb := h.botWord_eq
    rw [TangleB.crossing_botWord, TangleB.crossing_botWord] at hb
    have hu : up₀ = up₀' ∧ up₁ = up₁' := by
      cases up₀ <;> cases up₁ <;> cases up₀' <;> cases up₁' <;> simp at hb <;> simp
    obtain ⟨rfl, rfl⟩ := hu
    refine ⟨?_, rfl, rfl⟩
    by_contra hne
    obtain ⟨T₁, ⟨f, g, hf, hg, -, -, hg0, -, ha, hc⟩, F, hF, h0, h1⟩ := h
    obtain ⟨σ, τ, hσ, -⟩ :=
      exists_perm_arcLinking_eq_of_rescale hf hg hg0 ha hc h0 hF.2.1 hF.2.2.1 hF.2.2.2 h1
    cases pos <;> cases pos'
    · exact hne rfl
    · have h01 : σ.symm 0 ≠ σ.symm 1 := fun e => absurd (σ.symm.injective e) (by decide)
      have key := hσ (σ.symm 0) (σ.symm 1) h01
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at key
      exact arcArcLinking_crossing_ne up₀ up₁ σ.symm key.symm
    · exact arcArcLinking_crossing_ne up₀ up₁ σ (hσ 0 1 (by decide))
    · exact hne rfl
  · rintro ⟨rfl, rfl, rfl⟩
    exact FreeEndIsotopic.refl _

/-- The generators of the braid groups and their inverses exist as tangles: a crossing can be
placed to the right of the strands of any word `u` and the result to the left of the strands of
any word `v`, all of these tangles having the height `1`. -/
theorem exists_isTensor_strands_crossing_strands (u v : List Bool) (pos : Bool) :
    ∃ (A : TangleB (u.length + 2) 0) (B : TangleB (u.length + 2 + v.length) 0),
      (strands u).IsTensor (crossing pos true true) A ∧ A.IsTensor (strands v) B := by
  obtain ⟨A, hA⟩ := exists_isTensor (strands u) (crossing pos true true) rfl
  obtain ⟨B, hB⟩ := exists_isTensor A (strands v) (hA.height_left.trans rfl)
  exact ⟨A, B, hA, hB⟩

/-- The two crossings are inverse to each other. There is a product of `X₊` on top of `X₋`,
and one of `X₋` on top of `X₊`, both with all strands directed upwards, that is isotopic to two
parallel strands directed upwards: the second Reidemeister move, or Turaev's move `T2`. -/
theorem crossing_isProduct_opposite_isotopic_strands (pos : Bool) :
    ∃ T : TangleB 2 0, (crossing pos true true).IsProduct (crossing (!pos) true true) T ∧
      T.IsotopicB (strands [false, false]) :=
  ⟨doubleCrossing pos, isProduct_doubleCrossing pos, isotopic_doubleCrossing pos⟩

/-- The braid relation `(X ⊗ id) · (id ⊗ X) · (X ⊗ id) = (id ⊗ X) · (X ⊗ id) · (id ⊗ X)`, the
third Reidemeister move (Turaev's move `T3`), for `X = X₊` and for `X = X₋` with all strands
directed upwards: for a crossing with a vertical strand to its right, `A`, and a vertical strand
with a crossing to its right, `B`, the two triple products exist, and every product of a product
of `A` and `B` with `A` is isotopic with fixed ends to every product of a product of `B` and `A`
with `B`. -/
theorem crossing_braid_relation (pos : Bool) :
    (∃ (A B P Q P' Q' : TangleB 3 0), (crossing pos true true).IsTensor (strands [false]) A ∧
      (strands [false]).IsTensor (crossing pos true true) B ∧ A.IsProduct B P ∧
      P.IsProduct A Q ∧ B.IsProduct A P' ∧ P'.IsProduct B Q') ∧
    ∀ (A B P Q P' Q' : TangleB 3 0), (crossing pos true true).IsTensor (strands [false]) A →
      (strands [false]).IsTensor (crossing pos true true) B → A.IsProduct B P →
      P.IsProduct A Q → B.IsProduct A P' → P'.IsProduct B Q' → Q.FixedEndIsotopic Q' := by
  refine ⟨?_, fun _ _ _ _ _ _ hA hB hP hQ hP' hQ' =>
    fixedEndIsotopic_of_isProduct_braid pos hA hB hP hQ hP' hQ'⟩
  obtain ⟨A, hA⟩ := exists_isTensor (crossing pos true true) (strands [false]) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (strands [false]) (crossing pos true true) rfl
  obtain ⟨P, hP, hQ⟩ := exists_isProduct_braidLeft pos hA hB
  obtain ⟨P', hP', hQ'⟩ := exists_isProduct_braidRight pos hA hB
  exact ⟨A, B, P, braidLeft pos, P', braidRight pos, hA, hB, hP, hQ, hP', hQ'⟩

/-- A curl of a crossing can be removed: the first Reidemeister move, or Turaev's move `T1`,
`(id ⊗ max) · (X₊ ⊗ id) · (id ⊗ min) = id = (id ⊗ max) · (X₋ ⊗ id) · (id ⊗ min)`, for the
positive crossing (`pos = true`) and for the negative one. A downward strand with a leftward
cap to its right, `A`, on top of a crossing of two downward strands with an upward strand to
its right, `B`, on top of a downward strand with a rightward cup to its right, `C`, make one
arc: these products exist, and every product of `A` with a product of `B` and `C` is isotopic
with free ends to one vertical strand directed downwards. -/
theorem crossing_curl_freeEndIsotopic_strands (pos : Bool) :
    (∃ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (Q : TangleB 1 0),
      (strands [true]).IsTensor (cap false) A ∧
      (crossing pos false false).IsTensor (strands [false]) B ∧
      (strands [true]).IsTensor (cup true) C ∧ B.IsProduct C P ∧ A.IsProduct P Q) ∧
    ∀ (A : TangleB 2 0) (B : TangleB 3 0) (C P : TangleB 2 0) (Q : TangleB 1 0),
      (strands [true]).IsTensor (cap false) A →
      (crossing pos false false).IsTensor (strands [false]) B →
      (strands [true]).IsTensor (cup true) C → B.IsProduct C P → A.IsProduct P Q →
      Q.FreeEndIsotopic (strands [true]) := by
  obtain ⟨A, hA⟩ := exists_isTensor (strands [true]) (cap false) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (crossing pos false false) (strands [false]) rfl
  obtain ⟨C, hC⟩ := exists_isTensor (strands [true]) (cup true) rfl
  cases pos
  · exact ⟨⟨A, B, C, posCurlBase.mirror, posCurl.mirror, hA, hB, hC,
        isProduct_mirror_posCurlBase hB hC, isProduct_mirror_posCurl hA⟩,
      fun _ _ _ _ _ hA hB hC hP hQ => freeEndIsotopic_strands_of_isProduct_curl_neg hA hB hC hP hQ⟩
  · exact ⟨⟨A, B, C, posCurlBase, posCurl, hA, hB, hC, isProduct_posCurlBase hB hC,
        isProduct_posCurl hA⟩,
      fun _ _ _ _ _ hA hB hC hP hQ => freeEndIsotopic_strands_of_isProduct_curl hA hB hC hP hQ⟩

/-! ### The cap and the cup -/

/-- The cap directed rightwards starts at its left foot on the bottom line. -/
theorem cap_arc_zero : (cap true).arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  change Curve.directed true (Curve.bendArc (1 / 2) 1 false) 0 = _
  simp [Curve.directed, Curve.bendArc_zero]

/-- The cap directed rightwards ends at its right foot on the bottom line. -/
theorem cap_arc_one : (cap true).arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  change Curve.directed true (Curve.bendArc (1 / 2) 1 false) 1 = _
  simp [Curve.directed, Curve.bendArc_one]
  norm_num

/-- The cap directed leftwards starts at its right foot. -/
theorem cap_leftward_arc_zero : (cap false).arc 0 0 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) := by
  change Curve.directed false (Curve.bendArc (1 / 2) 1 false) 0 = _
  simp [Curve.directed, Curve.bendArc_one]
  norm_num

/-- The cap turns at the point over `x = 1` at the height `1/2`. -/
theorem cap_arc_half (rightward : Bool) :
    (cap rightward).arc 0 (1 / 2) = ((1 : ℝ), (0 : ℝ), (1 / 2 : ℝ)) := by
  change Curve.directed rightward (Curve.bendArc (1 / 2) 1 false) (1 / 2) = _
  rw [Curve.directed_half, Curve.bendArc_half]
  norm_num

/-- The height along a cap has a single maximum: it stays below `1/2` except at the middle
parameter. -/
theorem cap_height_lt (rightward : Bool) {t : ℝ} (ht : t ≠ 1 / 2) :
    ((cap rightward).arc 0 t).2.2 < 1 / 2 := by
  change (Curve.directed rightward (Curve.bendArc (1 / 2) 1 false) t).2.2 < 1 / 2
  simp only [Curve.directed, Curve.bendArc, Bool.false_eq_true, if_false]
  apply Curve.smoothHump_lt_half
  cases rightward
  · simp only [Bool.false_eq_true, if_false]
    intro h
    exact ht (by linarith)
  · simpa using ht

/-- The cup directed rightwards starts at its left end point on the top line. -/
theorem cup_arc_zero : (cup true).arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  change Curve.directed true (Curve.bendArc (1 / 2) 1 true) 0 = _
  simp [Curve.directed, Curve.bendArc_zero]

/-- The cup directed rightwards ends at its right end point on the top line. -/
theorem cup_arc_one : (cup true).arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  change Curve.directed true (Curve.bendArc (1 / 2) 1 true) 1 = _
  simp [Curve.directed, Curve.bendArc_one]
  norm_num

/-- The cup is the mirror image of the cap in the horizontal plane at the height `1/2`. -/
theorem cup_arc_eq_mirror_cap (rightward : Bool) (t : ℝ) :
    (cup rightward).arc 0 t = (((cap rightward).arc 0 t).1, ((cap rightward).arc 0 t).2.1,
      1 - ((cap rightward).arc 0 t).2.2) := by
  change Curve.directed rightward (Curve.bendArc (1 / 2) 1 true) t =
    ((Curve.directed rightward (Curve.bendArc (1 / 2) 1 false) t).1,
      (Curve.directed rightward (Curve.bendArc (1 / 2) 1 false) t).2.1,
      1 - (Curve.directed rightward (Curve.bendArc (1 / 2) 1 false) t).2.2)
  simp [Curve.directed, Curve.bendArc]

/-- The cap directed leftwards is the cap directed rightwards run backwards. -/
theorem cap_leftward_arc (t : ℝ) : (cap false).arc 0 t = (cap true).arc 0 (1 - t) :=
  rfl

/-- The cup directed leftwards is the cup directed rightwards run backwards. -/
theorem cup_leftward_arc (t : ℝ) : (cup false).arc 0 t = (cup true).arc 0 (1 - t) :=
  rfl

/-- The curve chosen for the cap does not matter. Every tangle of one arc in the box of width
`2` and height `1` that runs from the point over `x = 1/2` of the bottom line to the point over
`x = 3/2` of the bottom line, its `x`-coordinate having positive derivative in between, is
fixed-end isotopic to the cap directed rightwards. -/
theorem cap_unique (T : TangleB 1 0) (hw : T.width = 2) (hh : T.height = 1)
    (h0 : T.arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (h1 : T.arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)))
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun u => (T.arc 0 u).1) t) :
    T.FixedEndIsotopic (cap true) :=
  fixedEndIsotopic_cap T hw hh h0 h1 hx

/-- The curve chosen for the cup does not matter: the same on the top line. -/
theorem cup_unique (T : TangleB 1 0) (hw : T.width = 2) (hh : T.height = 1)
    (h0 : T.arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)))
    (h1 : T.arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)))
    (hx : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < deriv (fun u => (T.arc 0 u).1) t) :
    T.FixedEndIsotopic (cup true) :=
  fixedEndIsotopic_cup T hw hh h0 h1 hx

/-- The upper half of the circle of radius `1/2` about the point `(1, 0, 0)`, run from left to
right, is a tangle in the box of width `2` and height `1` that is fixed-end isotopic to the
cap. -/
theorem round_cap_fixedEndIsotopic_cap :
    ∃ T : TangleB 1 0, T.width = 2 ∧ T.height = 1 ∧
      (∀ t, T.arc 0 t =
        (1 - 1 / 2 * Real.cos (Real.pi * t), (0 : ℝ), 1 / 2 * Real.sin (Real.pi * t))) ∧
      T.FixedEndIsotopic (cap true) := by
  refine ⟨halfCircleCap 2 1 1 (1 / 2) true (by norm_num) (by norm_num) (by norm_num)
    (by norm_num), rfl, rfl, fun t => ?_, ?_⟩
  · change Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) t = _
    simp [Curve.arch, signedRadius]
  · refine fixedEndIsotopic_cap _ rfl rfl ?_ ?_ fun t ht => ?_
    · change Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) 0 = _
      rw [Curve.arch_zero]
      simp [signedRadius]
      norm_num
    · change Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) 1 = _
      rw [Curve.arch_one]
      simp [signedRadius]
      norm_num
    · change 0 < deriv (fun u => (Curve.arch 1 0 (signedRadius true (1 / 2)) (1 / 2) u).1) t
      rw [← Curve.deriv_fst ((Curve.contDiff_arch _ _ _ _).differentiable (by simp) t),
        Curve.deriv_arch]
      have hs : 0 < Real.sin (Real.pi * t) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht.1)
          (by nlinarith [Real.pi_pos, ht.2])
      have hr : signedRadius true (1 / 2) = 1 / 2 := by simp [signedRadius]
      rw [hr]
      exact mul_pos (mul_pos Real.pi_pos (by norm_num)) hs

/-- The word of a cap on the bottom line. -/
theorem cap_botWord (rightward : Bool) : (cap rightward).botWord = [!rightward, rightward] :=
  TangleB.cap_botWord rightward

/-- A cap has no end point on the top line. -/
theorem cap_topWord (rightward : Bool) : (cap rightward).topWord = [] :=
  TangleB.cap_topWord rightward

/-- The word of a cup on the top line. -/
theorem cup_topWord (rightward : Bool) : (cup rightward).topWord = [rightward, !rightward] :=
  TangleB.cup_topWord rightward

/-- A cup has no end point on the bottom line. -/
theorem cup_botWord (rightward : Bool) : (cup rightward).botWord = [] :=
  TangleB.cup_botWord rightward

/-- The cap directed rightwards cannot be deformed into the cap directed leftwards, even if the
end points are allowed to move. -/
theorem cap_not_freeEndIsotopic_reverse : ¬ (cap true).FreeEndIsotopic (cap false) := by
  intro h
  have := h.botWord_eq
  rw [TangleB.cap_botWord, TangleB.cap_botWord] at this
  simp at this

/-- A cap cannot be deformed into a cup. -/
theorem cap_not_freeEndIsotopic_cup (r r' : Bool) : ¬ (cap r).FreeEndIsotopic (cup r') := by
  intro h
  have := h.botWord_eq
  rw [TangleB.cap_botWord, TangleB.cup_botWord] at this
  simp at this

/-! ### The zigzag relations -/

/-- The zigzag relation `(max ⊗ id) · (id ⊗ min) = id`, Turaev's move `T4` for `up = true` and
`T4'` for `up = false`: a cap with a vertical strand to its right can be put on top of a
vertical strand with a cup to its right, and every such product is isotopic with free ends to
one vertical strand. The arc of the product runs upwards for `up = true`, passing the cap and
the cup from left to right, and downwards for `up = false`. -/
theorem cap_isProduct_cup_freeEndIsotopic_strands (up : Bool) :
    (∃ (A B : TangleB 2 0) (Z : TangleB 1 0), (cap up).IsTensor (strands [!up]) A ∧
      (strands [!up]).IsTensor (cup up) B ∧ A.IsProduct B Z) ∧
    ∀ (A B : TangleB 2 0) (Z : TangleB 1 0), (cap up).IsTensor (strands [!up]) A →
      (strands [!up]).IsTensor (cup up) B → A.IsProduct B Z →
      Z.FreeEndIsotopic (strands [!up]) :=
  ⟨exists_isProduct_cap_cup up,
    fun _ _ _ hA hB hZ => freeEndIsotopic_strands_of_isProduct_cap_cup up hA hB hZ⟩

/-- The zigzag relation `(id ⊗ max) · (min ⊗ id) = id`, the other half of Turaev's moves `T4`
(for `up = true`) and `T4'` (for `up = false`): a vertical strand with a cap to its right can be
put on top of a cup with a vertical strand to its right, and every such product is isotopic
with free ends to one vertical strand. The arc of the product runs upwards for `up = true`,
passing the cap and the cup from right to left, and downwards for `up = false`. -/
theorem cup_isProduct_cap_freeEndIsotopic_strands (up : Bool) :
    (∃ (A B : TangleB 2 0) (Z : TangleB 1 0), (strands [!up]).IsTensor (cap (!up)) A ∧
      (cup (!up)).IsTensor (strands [!up]) B ∧ A.IsProduct B Z) ∧
    ∀ (A B : TangleB 2 0) (Z : TangleB 1 0), (strands [!up]).IsTensor (cap (!up)) A →
      (cup (!up)).IsTensor (strands [!up]) B → A.IsProduct B Z →
      Z.FreeEndIsotopic (strands [!up]) :=
  ⟨exists_isProduct_cup_cap up,
    fun _ _ _ hA hB hZ => freeEndIsotopic_strands_of_isProduct_cup_cap up hA hB hZ⟩

/-- The zigzag of a cap and a cup does not straighten when the directions do not fit: a cap
directed rightwards cannot be put, with an upward strand to its right, on top of a downward
strand with a cup to its right. -/
theorem cap_not_isProduct_cup_of_directions (A B : TangleB 2 0) (Z : TangleB 1 0)
    (hA : (cap true).IsTensor (strands [false]) A)
    (hB : (strands [true]).IsTensor (cup true) B) : ¬ A.IsProduct B Z := by
  intro hZ
  have h := (hZ.ends_iff (1 / 2) (0, 0, 1)).1
    ((hA.mem_orientedCarrier_iff).2 (Or.inl
      ((cap_mem_orientedCarrier_bottom true (1 / 2) (0, 0, 1)).2
        ⟨rfl, rfl, Or.inl ⟨rfl, by norm_num⟩⟩)))
  rw [hB.height_left] at h
  rcases (hB.mem_orientedCarrier_iff).1 h with h1 | h1
  · have h2 := (mem_orientedCarrier_strands_singleton true _).1 h1
    have h3 : ((0 : ℝ), (0 : ℝ), (1 : ℝ)).2.2 < 0 := by simpa using h2.2.2.2.2.2
    norm_num at h3
  · rw [strands_singleton_width] at h1
    have e : (((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) : ℝ × ℝ × ℝ) - (1, 0, 0) = (1 / 2 - 1, 0, 1) := by
      simp
    have h1' : ((((1 / 2 : ℝ) - 1, (0 : ℝ), (1 : ℝ)) : ℝ × ℝ × ℝ), ((0 : ℝ), (0 : ℝ), (1 : ℝ))) ∈
        (cup true).orientedCarrier := by
      rw [← e]
      exact h1
    have h2 := (cup_mem_orientedCarrier_top true _ _).1 h1'
    rcases h2.2.2 with ⟨h3, -⟩ | ⟨h3, -⟩ <;> norm_num at h3

/-! ### A cap slides past a crossing -/

/-- A cap slides past a crossing: Turaev's move `T5`,
`(id ⊗ max) · (X₊ ⊗ id) = (max ⊗ id) · (id ⊗ X₋)`, for `pos = true`, and his move `T5'`,
`(id ⊗ max) · (X₋ ⊗ id) = (max ⊗ id) · (id ⊗ X₊)`, for `pos = false`, with the cap directed to
the right and the strand that crosses it directed upwards. Let `A` be an upward strand with a
cap to its right, `B` a crossing with a downward strand to its right, `A'` a cap with an upward
strand to its right and `B'` an upward strand with the opposite crossing to its right, whose
second strand is directed downwards. The products of `A` on top of `B` and of `A'` on top of
`B'` exist, and every product of the first kind is isotopic with free ends to every product of
the second kind: the strand that passes under (or over) the left leg of the cap is moved to
pass under (or over) its right leg. -/
theorem cap_slide_crossing (pos : Bool) :
    (∃ (A A' : TangleB 2 0) (B B' : TangleB 3 0) (Q Q' : TangleB 2 0),
      (strands [false]).IsTensor (cap true) A ∧
      (crossing pos true true).IsTensor (strands [true]) B ∧
      (cap true).IsTensor (strands [false]) A' ∧
      (strands [false]).IsTensor (crossing (!pos) true false) B' ∧
      A.IsProduct B Q ∧ A'.IsProduct B' Q') ∧
    ∀ (A A' : TangleB 2 0) (B B' : TangleB 3 0) (Q Q' : TangleB 2 0),
      (strands [false]).IsTensor (cap true) A →
      (crossing pos true true).IsTensor (strands [true]) B →
      (cap true).IsTensor (strands [false]) A' →
      (strands [false]).IsTensor (crossing (!pos) true false) B' →
      A.IsProduct B Q → A'.IsProduct B' Q' → Q.FreeEndIsotopic Q' := by
  refine ⟨?_, fun _ _ _ _ _ _ hA hB hA' hB' hQ hQ' =>
    freeEndIsotopic_of_isProduct_capSlide pos hA hB hA' hB' hQ hQ'⟩
  obtain ⟨A, hA⟩ := exists_isTensor (strands [false]) (cap true) rfl
  obtain ⟨B, hB⟩ := exists_isTensor (crossing pos true true) (strands [true]) rfl
  obtain ⟨A', hA'⟩ := exists_isTensor (cap true) (strands [false]) rfl
  obtain ⟨B', hB'⟩ := exists_isTensor (strands [false]) (crossing (!pos) true false) rfl
  exact ⟨A, A', B, B', _, _, hA, hB, hA', hB', isProduct_capSlide_zero pos hA hB,
    isProduct_capSlide_one pos hA' hB'⟩

/-! ### The unknot: a cap on top of a cup -/

/-- The simplest link as a product of elementary tangles, `max · min`: the cap directed leftwards
on top of the cup directed rightwards is the unknot. A product of the two exists; every product
of the two has no arc and exactly one closed curve; and every product is fixed-end isotopic to
the round circle of radius `1/2` about the point `(1, 0, 1)` in the box of width and height `2`,
run anticlockwise as seen from the side of negative `y`. -/
theorem cap_isProduct_cup_fixedEndIsotopic_circle :
    (∃ U : TangleB 0 1, (cap false).IsProduct (cup true) U) ∧
    (∀ (m n : ℕ) (U : TangleB m n), (cap false).IsProduct (cup true) U → m = 0 ∧ n = 1) ∧
    ∀ U : TangleB 0 1, (cap false).IsProduct (cup true) U →
      ∃ R : TangleB 0 1, R.width = 2 ∧ R.height = 2 ∧
        (∀ t, R.circle 0 t = (1 + 1 / 2 * Real.cos (2 * Real.pi * t), (0 : ℝ),
          1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
        U.FixedEndIsotopic R := by
  refine ⟨exists_circle_isProduct_cap_cup,
    fun _ _ _ hU => eq_zero_and_eq_one_of_isProduct_cap_cup hU, fun U hU => ?_⟩
  exact ⟨_, rfl, by norm_num [roundCircle], fun _ => rfl,
    fixedEndIsotopic_roundCircle_of_isProduct_cap_cup hU⟩

/-- The same for the other directions: the cap directed rightwards on top of the cup directed
leftwards is the round circle run clockwise. -/
theorem cap_isProduct_cup_fixedEndIsotopic_circle_clockwise :
    (∃ U : TangleB 0 1, (cap true).IsProduct (cup false) U) ∧
    (∀ (m n : ℕ) (U : TangleB m n), (cap true).IsProduct (cup false) U → m = 0 ∧ n = 1) ∧
    ∀ U : TangleB 0 1, (cap true).IsProduct (cup false) U →
      ∃ R : TangleB 0 1, R.width = 2 ∧ R.height = 2 ∧
        (∀ t, R.circle 0 t = (1 - 1 / 2 * Real.cos (2 * Real.pi * t), (0 : ℝ),
          1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
        U.FixedEndIsotopic R := by
  refine ⟨exists_circle_isProduct_cap_cup_true,
    fun _ _ _ hU => eq_zero_and_eq_one_of_isProduct_cap_cup_true hU, fun U hU => ?_⟩
  refine ⟨_, rfl, by norm_num [TangleB.flip, roundCircle], fun t => ?_,
    fixedEndIsotopic_flip_roundCircle_of_isProduct_cap_cup hU⟩
  show flipPoint true false 2 (1 + 1) (Curve.circle 1 1 (1 / 2) t) = _
  simp only [flipPoint, flipCoord, Curve.circle, if_true, Bool.false_eq_true, if_false,
    Prod.mk.injEq, and_true]
  ring

/-- A cap cannot be put on top of a cup directed the same way: at the two points where they
would be joined the directions do not fit. -/
theorem cap_not_isProduct_cup (r : Bool) {m n : ℕ} (U : TangleB m n) :
    ¬ (cap r).IsProduct (cup r) U := fun h => by
  have := h.botWord_eq_topWord
  rw [TangleB.cap_botWord, TangleB.cup_topWord] at this
  cases r <;> simp at this

end TangleB.ElementarySanity
