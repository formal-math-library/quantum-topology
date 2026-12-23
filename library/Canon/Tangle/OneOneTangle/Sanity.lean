/-
Tests for `Canon.Tangle.OneOneTangle`: (1,1)-tangles in a box.
-/
import Canon.Tangle.OneOneTangle
import Canon.Tangle.OrientedOneOne
import Canon.Lemmas.Tangle.OneOneTangle
import Canon.Lemmas.Tangle.StrandExamples
import Canon.Lemmas.Tangle.Zigzag
import Canon.Lemmas.Tangle.ElementaryDiagram
import Canon.Lemmas.Tangle.CircleExamples

/-!
# Tests for (1,1)-tangles in a box

* Examples of (1,1)-tangles: the vertical strand in a box of any width, the strand with a circle
  beside it, the strand with a hump. Tangles that are not: a strand that ends to the right of
  the point above its start, a strand run downwards, a strand between planes at distance two, a
  strand over another point than the fixed one.
* A (1,1)-tangle meets the two planes in the two end points of its interval only; the end points
  are the same for all (1,1)-tangles in one box; the circles may be run either way but not the
  interval; a (1,1)-tangle that is vertical near its end points is an upward oriented
  (1,1)-tangle; fixed-end isotopy keeps the (1,1)-tangles.
-/

namespace TangleB

namespace OneOneTangleSanity

open Set

variable {c : ℕ}

/-! ### Examples of (1,1)-tangles -/

/-- The vertical strand over the midpoint of a box of any width, run upwards between the planes
`z = 0` and `z = 1`, is a (1,1)-tangle: the trivial one, without circles. -/
theorem isOneOneTangle_risingStrandIn (w : ℝ) (hw : 0 < w) :
    (risingStrandIn w hw).IsOneOneTangle := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [risingStrandIn_arc, risingStrandIn_width]
  · rw [risingStrandIn_arc, risingStrandIn_width]

/-- The vertical strand with a round circle beside it, at any height strictly between the two
planes, is a (1,1)-tangle with one circle. -/
theorem isOneOneTangle_strandAndRingAt (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    (strandAndRingAt z hz0 hz1).IsOneOneTangle := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [strandAndRingAt_arc, strandAndRingAt_width]
  · rw [strandAndRingAt_arc, strandAndRingAt_width]

/-- The strand with a hump, on which the height is not monotone, run from the lower end point
`(1/2, 0, 0)` to the upper end point `(1/2, 0, 1)`, is a (1,1)-tangle. -/
theorem isOneOneTangle_humpKnot_reverse :
    ((humpKnot 1 one_pos).reverse (fun _ => true) (fun _ => false)).IsOneOneTangle := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [reverse_arc, reverse_width, humpKnot_arc, humpKnot_width]
    show humpStrand (1 / 2) (1 / 4) 1 (1 - 0) = _
    rw [sub_zero, humpStrand_one]
  · rw [reverse_arc, reverse_width, humpKnot_arc, humpKnot_width]
    show humpStrand (1 / 2) (1 / 4) 1 (1 - 1) = _
    rw [sub_self, humpStrand_zero]

/-! ### Tangles that are not (1,1)-tangles -/

/-- The straight strand from `(1/2, 0, 0)` to `(1/2 + a, 0, 1)` with `a ≠ 0` is not a
(1,1)-tangle: its upper end point is not the point above its lower end point. -/
theorem not_isOneOneTangle_risingSlantedStrand (a : ℝ) (ha : a ∈ Icc (0 : ℝ) (1 / 4))
    (h : a ≠ 0) : ¬ (risingSlantedStrand a ha).IsOneOneTangle := by
  rintro ⟨-, -, h1⟩
  rw [risingSlantedStrand_arc, risingSlantedStrand_width] at h1
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1
  simp only at hx
  exact h (by linarith)

/-- The vertical strand between the planes `z = 0` and `z = 2` is not a (1,1)-tangle. -/
theorem not_isOneOneTangle_risingStrand_two : ¬ (risingStrand 2 two_pos).IsOneOneTangle := by
  rintro ⟨h, -, -⟩
  rw [risingStrand_height] at h
  norm_num at h

/-- A (1,1)-tangle with its interval run backwards, from the upper end point to the lower one, is
not a (1,1)-tangle: the interval of a (1,1)-tangle is oriented from the lower plane to the upper
one. -/
theorem IsOneOneTangle.not_reverse_arc {T : TangleB 1 c} (hT : T.IsOneOneTangle)
    (r : Fin c → Bool) : ¬ (T.reverse (fun _ => true) r).IsOneOneTangle := by
  rintro ⟨-, h0, -⟩
  rw [reverse_arc, reverse_width] at h0
  have h0' : T.arc 0 1 = (T.width / 2, 0, 0) := by
    have : revParam true 0 = 1 := by simp [revParam]
    rwa [this] at h0
  rw [hT.2.2] at h0'
  have hz := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0'
  norm_num at hz

/-- The vertical strand over the point `(1/4, 0)` of the box of unit width, run upwards, with a
circle beside it, is not a (1,1)-tangle: its end points are not the fixed ones, over the midpoint
`(1/2, 0)`. -/
theorem not_isOneOneTangle_strandAndCircle_reverse :
    ¬ ((strandAndCircle 1 one_pos).reverse (fun _ => true) (fun _ => false)).IsOneOneTangle := by
  rintro ⟨-, h0, -⟩
  rw [reverse_arc, reverse_width, strandAndCircle_arc, strandAndCircle_width] at h0
  have hx := congrArg (fun p : ℝ × ℝ × ℝ => p.1) h0
  norm_num at hx

/-! ### Properties of (1,1)-tangles -/

/-- A (1,1)-tangle meets the lower plane exactly in the initial point `(p, 0)` of its
interval. -/
theorem IsOneOneTangle.carrier_inter_bottom {T : TangleB 1 c} (hT : T.IsOneOneTangle) :
    T.carrier ∩ {q | q.2.2 = 0} = {(T.width / 2, 0, 0)} := by
  ext q
  constructor
  · rintro ⟨hq, hz⟩
    rw [mem_singleton_iff, ← hT.2.1]
    refine T.eq_arc_zero_of_mem_carrier ?_ hq hz
    rw [hT.2.2, hT.1]
  · intro hq
    rw [mem_singleton_iff] at hq
    subst hq
    refine ⟨Or.inl (mem_iUnion.2 ⟨0, 0, left_mem_Icc.2 zero_le_one, hT.2.1⟩), rfl⟩

/-- A (1,1)-tangle meets the upper plane exactly in the final point `(p, 1)` of its interval. -/
theorem IsOneOneTangle.carrier_inter_top {T : TangleB 1 c} (hT : T.IsOneOneTangle) :
    T.carrier ∩ {q | q.2.2 = 1} = {(T.width / 2, 0, 1)} := by
  ext q
  constructor
  · rintro ⟨hq, hz⟩
    rw [mem_singleton_iff, ← hT.2.2]
    refine T.eq_arc_one_of_mem_carrier ?_ hq ?_
    · rw [hT.2.1]
    · rw [hT.1]
      exact hz
  · intro hq
    rw [mem_singleton_iff] at hq
    subst hq
    refine ⟨Or.inl (mem_iUnion.2 ⟨0, 1, right_mem_Icc.2 zero_le_one, hT.2.2⟩), rfl⟩

/-- The boundary points are fixed: two (1,1)-tangles in boxes of the same width have the same
end points, whatever their numbers of circles. -/
theorem IsOneOneTangle.arc_ends_eq {c' : ℕ} {T : TangleB 1 c} {T' : TangleB 1 c'}
    (hT : T.IsOneOneTangle) (hT' : T'.IsOneOneTangle) (hw : T.width = T'.width) :
    T.arc 0 0 = T'.arc 0 0 ∧ T.arc 0 1 = T'.arc 0 1 := by
  rw [hT.2.1, hT.2.2, hT'.2.1, hT'.2.2, hw]
  exact ⟨rfl, rfl⟩

/-- Running circles backwards keeps a (1,1)-tangle a (1,1)-tangle: the circles may be oriented
either way. -/
theorem isOneOneTangle_reverse_circles_iff (T : TangleB 1 c) (r : Fin c → Bool) :
    (T.reverse (fun _ => false) r).IsOneOneTangle ↔ T.IsOneOneTangle :=
  Iff.rfl

/-- A (1,1)-tangle whose interval is vertical near its two end points is an oriented
(1,1)-tangle whose interval is upward. -/
theorem IsOneOneTangle.exists_orientedOneOne {T : TangleB 1 c} (hT : T.IsOneOneTangle)
    (hv : ∃ ε > 0, ∀ t ∈ Set.Icc (0 : ℝ) 1, t < ε ∨ 1 - ε < t →
      (T.arc 0 t).1 = T.width / 2 ∧ (T.arc 0 t).2.1 = 0) :
    ∃ O : OrientedOneOne c, O.toTangleB = T ∧ O.upward = true := by
  refine ⟨⟨T, hT.1, true, ?_, hv⟩, rfl, rfl⟩
  rw [if_pos rfl, hT.2.1, hT.2.2, hT.1]
  exact ⟨rfl, rfl⟩

/-- A tangle that is fixed-end isotopic to a (1,1)-tangle is a (1,1)-tangle. -/
theorem IsOneOneTangle.of_fixedEndIsotopic {T T' : TangleB 1 c} (hT : T.IsOneOneTangle)
    (h : T.FixedEndIsotopic T') : T'.IsOneOneTangle := by
  refine ⟨h.height_eq.symm.trans hT.1, ?_, ?_⟩
  · rw [h.arc_zero_eq, hT.2.1, h.width_eq]
  · rw [h.arc_one_eq, hT.2.2, h.width_eq]

end OneOneTangleSanity

end TangleB
