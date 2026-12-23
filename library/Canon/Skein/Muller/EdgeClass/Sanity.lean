/-
Tests for the class of an edge of a triangulation in the skein algebra of a marked surface.
-/
import Canon.Skein.Muller.EdgeClass
import Canon.Lemmas.Algebra.GaussianModThree
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.Orientation.OpensAgree
import Canon.Lemmas.Skein.ArcTurns
import Canon.Lemmas.Skein.ArcTurnsFunctional
import Canon.Lemmas.Skein.EdgeClass.FaceUnique
import Canon.Lemmas.Skein.EdgeClass.LoopSide
import Canon.Lemmas.Skein.HalfPlaneTriangle
import Canon.Lemmas.Skein.MullerBaseChangeMap
import Canon.Lemmas.Skein.MullerEnds
import Canon.Lemmas.Skein.MullerMirror
import Canon.Lemmas.Skein.MullerSideArc
import Canon.Lemmas.Skein.VerticalArcOrder
import Canon.Lemmas.Surface.CornerChain
import Canon.Lemmas.Surface.CornerCycle
import Canon.Lemmas.Surface.IdealRealization.MirroredSmooth
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Skein.BoundaryTangle.Witnesses.DiscArc
import Canon.Skein.Muller.Witnesses.AnnulusArcs
import Canon.Skein.Muller.Witnesses.AnnulusTriangles
import Canon.Skein.Muller.Witnesses.DiscCommute
import Canon.Skein.Muller.Witnesses.MarkedDisc
import Canon.Skein.Muller.Witnesses.MarkedLoop
import Canon.Skein.Muller.Witnesses.MarkedLoopDisc
import Canon.Skein.Muller.Witnesses.MarkedSquare
import Canon.Skein.Muller.Witnesses.PuncturedCorners
import Canon.Skein.Muller.Witnesses.PuncturedLoop
import Canon.Skein.Muller.Witnesses.PuncturedLoopExchange
import Canon.Surface.IdealTriangulation.Smooth.Sanity

/-!
# Tests for the class of an edge of a triangulation

* The power of `v` for an arc along a side: it is `0` when no chain of corners joins the two
  ends of the side, it changes sign when the heights of the ends are exchanged, it is unique and
  one of `-1, 0, 1` when the heights differ, it depends on the heights only through their order,
  and it exists when the corners around the start do not form a cycle.  For a loop around a
  puncture, with a folded triangle inside and a triangle outside, the start of the loop is
  clockwise to its end in the folded triangle and the end is clockwise to the start in the outer
  face; the power is `-1` when the clockwise end is the higher, `1` when it is the lower, and
  the two faces give the same power.  On the annulus with
  one marked point on each of its two boundary circles, cut into two triangles, the start of each
  boundary circle is clockwise to its end: the power of an arc along the circle is `-1` when its
  start is the higher end and `1` when it is the lower, and it is `0` for the two arcs that join
  the two marked points.
* The exponent of the simultaneous ends is the exponent of the ends in a smooth positively
  oriented triangulation and minus it in a negatively oriented one; it is `0` between different
  vertices and for two ends of one height, which lie over different marked points; there is at
  most one; it depends only on the order of the heights; it exists for every smooth
  triangulation, of either handedness, without a cycle of corners at the start of the side; it
  changes sign with the orientation of the surface and is the same for the mirror image.
* The mirror image of a triangulation has the same classes of edges: the class does not depend
  on the way the faces are parametrised.
* The edge is a side of a face, and the class is a power of `v` times the class of a tangle with
  one component; the power is trivial when the two ends of the side are different vertices, and
  also unless the triangulation is smooth.
* An arc along a side of a face has a class, when the marked points lie on the boundary: the
  power of `v` given by the exponent of its simultaneous ends times the class of the tangle whose
  band is the arc.  This element is determined by the band, and it is the same for isotopic
  tangles whose ends are in the same order of heights: the class of an edge depends on the arc
  only through its isotopy class and that order.
* The two ends of the arc lie over marked points, and the rest of it over the triangulated part:
  without marked points nothing is the class of an edge.  The marked points lie on the boundary
  of the surface: with a marked point in the interior, or on a surface without boundary, nothing
  is the class of an edge.
* The arc of an edge is a vertical band and does not cross itself; when its two ends lie over
  different marked points, its middle line passes through each point of the surface at most
  once, the ends included.  When the map of the face extends continuously to the closed
  triangle, the arc along the side `k` starts over the image of the vertex `k` and ends over
  the image of the vertex `k + 1`.  The mirror image of a triangulation, in which the corners of
  every triangle are read in the opposite order, has the same arcs run through backwards.
* The closed half-plane with the two marked points `(0, 0)` and `(0, 1)` on its boundary line is
  triangulated by one ideal triangle, whose third vertex is at infinity.  The edge between the
  two marked points has a class, the class of the U-turn; the two other edges, which run to
  infinity, have none.
* The closed disc with three marked points on its boundary circle is triangulated by one ideal
  triangle.  Each of its three edges has a class: the class of the vertical band over the chord
  between two consecutive marked points, whatever the heights and the width of the band; every
  class of an edge is the class of a tangle.  Each edge has only one class: whatever the arc
  pushed into the triangle along the side, an element is a class of the edge exactly when it is
  the class of the band over the chord.  The classes of the two chords that end at one
  marked point satisfy Muller's boundary skein relation: `v⁻¹` times their product with the
  clockwise end higher is `v` times their product with the clockwise end lower.
  When `q + q⁻¹ = 1` a linear functional on the skein module takes the value `1` at every class
  of an edge, whatever the face, the arc and the heights: no class of an edge is zero, and no
  other multiple of a class of an edge is a class of it.
* Muller's own ring of coefficients, the Laurent polynomials `ℤ[T;T⁻¹]` with `v = T`: on the
  disc with three marked points each chord has its class, the boundary skein relation reads
  `T⁻¹ • (x₁ * x₀) = T • (x₀ * x₁)`, no class of an edge is zero, and `T • x` is not a class of
  an edge of which `x` is a class.  The last two change the coefficients along the homomorphism
  to the integers modulo `13` that sends `T` to `2`, where the functional of simple ends exists.
* The closed disc with four marked points on its boundary circle is cut into two ideal triangles
  by either of two diameters.  In both triangulations each of the five edges has a class, and a
  boundary edge has the same class in both: the class of the band over its chord; every class
  of an edge is the class of a tangle, the three corners of each triangle being at different
  marked points.
* One class for each edge of a triangulated disc.  On the closed disc with finitely many marked
  points, two arcs along sides of faces, of one or of two ideal triangulations, which join the
  same two different marked points, in either direction, give the same element of the skein
  module.  So each edge of the disc with three marked points has only one class; each of the
  five edges of the disc with four marked points has only one class for either diameter, the
  arc of the diameter being taken in either of the two triangles; and a boundary edge has the
  same classes for both diameters.
* The closed disc with a marked point on its boundary circle and one at its centre is cut into
  one folded triangle, smooth and positively oriented.  The boundary circle is a side with both
  ends at the marked point of the circle, the loop around the centre is an arc along it, and the
  exponent of its ends is `1` when the loop rises from its start to its end and `-1` when it
  falls.  The element given by a vertical band over the loop depends on the band only through
  the order of the heights of its two ends.  But the centre is a marked point inside the
  surface, which the skein module does not see: there the loop is a trivial arc, its class is
  `0`, and every vertical band over it gives the element `0` in both orders.  So this disc is
  not a marked surface, and no element is the class of one of its edges, for either
  orientation.  In the mirror image of the folded triangle the loop run through backwards is
  the arc along the circle.
* The closed disc without its centre, with a marked point on its boundary circle, is cut into
  the same folded triangle, whose third vertex is now a puncture.  The boundary circle is an
  edge with both ends at the marked point; its class is `v` times the class of the loop around
  the puncture when the loop rises and `v⁻¹` times it when the loop falls, and here the loop is
  not a trivial arc.  Every arc along the circle inside the triangle turns once around the
  puncture, from its lower to its higher end when it rises and from its higher to its lower end
  when it falls.  Over a ring with `3 = 0` in which `v ^ 2 = -1` (the field with nine elements
  has such a `v`), the number of turns is a linear functional on the skein module, and it takes
  the value `v` on every class of the circle, whatever the arc and whichever of its ends is the
  higher: no class of the circle is zero, no other multiple of a class of the circle is a class
  of it, the class of the loop without a power of `v` is not a class of the circle, and neither
  is the element with the two powers of `v` exchanged.  On the reversed punctured disc the same
  folded triangle is negatively oriented; there, as with its mirror image, the circle has its
  classes with the two powers of `v` exchanged, and the functional takes the value `v⁻¹` on
  every one of them.
* For every ring and every unit `v` the two orders of heights give one element: `v` times the
  class of a rising loop around the puncture is `v⁻¹` times the class of a falling one, which is
  Muller's boundary skein relation, and this one element is a class of the boundary circle.
* The choices in any surface.  An arc along a side, from an end of a boundary edge, has a class in
  every smooth triangulation.  When a face extends to a chart of the two corners of a side, arcs
  along the side with their ends in one order give one element, and an edge on one side of one
  face between two different marked points has at most one class.  The boundary circle of the
  punctured disc has exactly one class, for every ring and every unit `v`.  In a compact surface
  with finitely many marked points, all on the boundary, a boundary edge has exactly one class
  also when it is a loop, whichever end of the arc is taken higher; and an edge whose sides
  extend to charts of their open sides and corners has at most one class, whichever of its two
  faces the arc is pushed into.
* The compact annulus with one marked point on each boundary circle is cut into two triangles,
  neither folded.  Each of the four edges has exactly one class, the two inner arcs from either
  face; for each circle it is `v` times a rising and `v⁻¹` times a falling arc along it, and the
  other way round when the annulus is turned over.
* The bar involution (the reflection of the heights with `v ↦ v⁻¹`) carries classes of edges to
  classes of edges.  It fixes the class of the boundary circle of the punctured disc, while it
  multiplies by `v ^ 4` the element with the opposite convention for the power of `v`.
-/

namespace Skein.MullerSkeinSanity

open scoped Manifold Topology ContDiff

open Skein.MullerSkein Skein.MullerSkein.IsEdgeClass Skein.MarkedHalfPlane

open Surface (loopSide transGen_loopSide_inner transGen_loopSide_outer
  not_transGen_loopSide_folded)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {R : Type*} [CommRing R]
  {o : Manifold.Orientation (𝓡∂ 2) S} {v : Rˣ} {U : TopologicalSpace.Opens S}
  {T : Surface.IdealTriangulation U F E} {e : E} {x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)}

/-! ### The exponent of the ends -/

section EndExponent

variable {side : F → Fin 3 → E} {f : F} {k : Fin 3} {h₀ h₁ : ℝ} {n : ℤ}

/-- When no chain of glued corners joins the two ends of a side, the exponent of the ends of an
arc along it is `0`. -/
theorem isEndExponent_iff_of_not_transGen
    (h1 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1))
    (h2 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k)) :
    IsEndExponent side f k h₀ h₁ n ↔ n = 0 :=
  ⟨fun h => h.2.2 h1 h2, fun h => ⟨fun h' => absurd h' h1, fun h' => absurd h' h2, fun _ _ => h⟩⟩

/-- Exchanging the heights of the two ends changes the sign of the exponent. -/
theorem isEndExponent_swap (h : IsEndExponent side f k h₀ h₁ n) :
    IsEndExponent side f k h₁ h₀ (-n) := by
  refine ⟨fun h' => ⟨fun hh => ?_, fun hh => ?_⟩, fun h' => ⟨fun hh => ?_, fun hh => ?_⟩,
    fun h1 h2 => ?_⟩
  · have := (h.1 h').2 hh
    omega
  · have := (h.1 h').1 hh
    omega
  · have := (h.2.1 h').2 hh
    omega
  · have := (h.2.1 h').1 hh
    omega
  · have := h.2.2 h1 h2
    omega

/-- The exponent is `-1`, `0` or `1` when the two ends are at different heights. -/
theorem isEndExponent_mem (hh : h₀ ≠ h₁) (h : IsEndExponent side f k h₀ h₁ n) :
    n = -1 ∨ n = 0 ∨ n = 1 := by
  by_cases h1 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1)
  · rcases lt_or_gt_of_ne hh with hlt | hgt
    · exact Or.inr (Or.inr ((h.1 h1).2 hlt))
    · exact Or.inl ((h.1 h1).1 hgt)
  by_cases h2 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k)
  · rcases lt_or_gt_of_ne hh with hlt | hgt
    · exact Or.inl ((h.2.1 h2).1 hlt)
    · exact Or.inr (Or.inr ((h.2.1 h2).2 hgt))
  · exact Or.inr (Or.inl (h.2.2 h1 h2))

/-- The exponent is determined by the side and the heights of the two ends, when these are
different. -/
theorem isEndExponent_unique {m : ℤ} (hh : h₀ ≠ h₁) (h : IsEndExponent side f k h₀ h₁ n)
    (h' : IsEndExponent side f k h₀ h₁ m) : n = m := by
  by_cases h1 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1)
  · rcases lt_or_gt_of_ne hh with hlt | hgt
    · rw [(h.1 h1).2 hlt, (h'.1 h1).2 hlt]
    · rw [(h.1 h1).1 hgt, (h'.1 h1).1 hgt]
  by_cases h2 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k)
  · rcases lt_or_gt_of_ne hh with hlt | hgt
    · rw [(h.2.1 h2).1 hlt, (h'.2.1 h2).1 hlt]
    · rw [(h.2.1 h2).2 hgt, (h'.2.1 h2).2 hgt]
  · rw [h.2.2 h1 h2, h'.2.2 h1 h2]

/-- The exponent depends on the heights of the two ends only through their order: two arcs along
one side whose ends are in the same order of heights have the same exponent. -/
theorem isEndExponent_unique_of_order {h₀' h₁' : ℝ} {m : ℤ}
    (hord : 0 < (h₀ - h₁) * (h₀' - h₁')) (h : IsEndExponent side f k h₀ h₁ n)
    (h' : IsEndExponent side f k h₀' h₁' m) : n = m := by
  have key : (h₁ < h₀ ∧ h₁' < h₀') ∨ (h₀ < h₁ ∧ h₀' < h₁') := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hord with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨sub_pos.1 a, sub_pos.1 b⟩
    · exact Or.inr ⟨sub_neg.1 a, sub_neg.1 b⟩
  by_cases h1 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1)
  · rcases key with ⟨a, b⟩ | ⟨a, b⟩
    · rw [(h.1 h1).1 a, (h'.1 h1).1 b]
    · rw [(h.1 h1).2 a, (h'.1 h1).2 b]
  by_cases h2 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k)
  · rcases key with ⟨a, b⟩ | ⟨a, b⟩
    · rw [(h.2.1 h2).2 a, (h'.2.1 h2).2 b]
    · rw [(h.2.1 h2).1 a, (h'.2.1 h2).1 b]
  · rw [h.2.2 h1 h2, h'.2.2 h1 h2]

/-- An exponent exists when the corners around the start of the side do not form a cycle, as is
the case at an end of a boundary edge. -/
theorem exists_isEndExponent
    (hno : ¬ Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k))
    (h₀ h₁ : ℝ) : ∃ n, IsEndExponent side f k h₀ h₁ n := by
  by_cases h1 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1)
  · have h2 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k) :=
      fun h2 => hno (h1.trans h2)
    by_cases hh : h₁ < h₀
    · exact ⟨-1, fun _ => ⟨fun _ => rfl, fun h => absurd hh (not_lt.2 h.le)⟩,
        fun h => absurd h h2, fun h => absurd h1 h⟩
    · exact ⟨1, fun _ => ⟨fun h => absurd h hh, fun _ => rfl⟩, fun h => absurd h h2,
        fun h => absurd h1 h⟩
  by_cases h2 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k)
  · by_cases hh : h₀ < h₁
    · exact ⟨-1, fun h => absurd h h1, fun _ => ⟨fun _ => rfl, fun h => absurd hh (not_lt.2 h.le)⟩,
        fun _ h => absurd h2 h⟩
    · exact ⟨1, fun h => absurd h h1, fun _ => ⟨fun h => absurd h hh, fun _ => rfl⟩,
        fun _ h => absurd h2 h⟩
  · exact ⟨0, fun h => absurd h h1, fun h => absurd h h2, fun _ _ => rfl⟩

/-- Around a puncture in the interior the corners form a cycle and neither end of a loop is
clockwise to the other: an arc with both ends at such a vertex, at different heights, has no
exponent. -/
theorem not_isEndExponent_of_transGen (hh : h₀ ≠ h₁)
    (h1 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k) (f, k + 1))
    (h2 : Relation.TransGen (fun p q => Surface.CornerGlued side q p) (f, k + 1) (f, k)) :
    ¬ IsEndExponent side f k h₀ h₁ n := by
  intro h
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · have := (h.1 h1).2 hlt
    have := (h.2.1 h2).1 hlt
    omega
  · have := (h.1 h1).1 hgt
    have := (h.2.1 h2).2 hgt
    omega

/-- The loop read in the folded triangle, where its start is clockwise to its end: the exponent
is `-1` when the start is the higher end. -/
theorem isEndExponent_loopSide_inner_of_gt (h : h₁ < h₀) :
    IsEndExponent loopSide 1 0 h₀ h₁ n ↔ n = -1 := by
  refine ⟨fun hn => (hn.1 transGen_loopSide_inner.1).1 h, ?_⟩
  rintro rfl
  exact ⟨fun _ => ⟨fun _ => rfl, fun h' => absurd h (not_lt.2 h'.le)⟩,
    fun h' => absurd h' transGen_loopSide_inner.2, fun h' => absurd transGen_loopSide_inner.1 h'⟩

/-- The loop read in the folded triangle: the exponent is `1` when the start is the lower
end. -/
theorem isEndExponent_loopSide_inner_of_lt (h : h₀ < h₁) :
    IsEndExponent loopSide 1 0 h₀ h₁ n ↔ n = 1 := by
  refine ⟨fun hn => (hn.1 transGen_loopSide_inner.1).2 h, ?_⟩
  rintro rfl
  exact ⟨fun _ => ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => rfl⟩,
    fun h' => absurd h' transGen_loopSide_inner.2, fun h' => absurd transGen_loopSide_inner.1 h'⟩

/-- The loop read in the outer face, where its end is clockwise to its start: the exponent is
`-1` when the end is the higher end. -/
theorem isEndExponent_loopSide_outer_of_lt (h : h₀ < h₁) :
    IsEndExponent loopSide 0 0 h₀ h₁ n ↔ n = -1 := by
  refine ⟨fun hn => (hn.2.1 transGen_loopSide_outer.1).1 h, ?_⟩
  rintro rfl
  exact ⟨fun h' => absurd h' transGen_loopSide_outer.2,
    fun _ => ⟨fun _ => rfl, fun h' => absurd h (not_lt.2 h'.le)⟩,
    fun _ h' => absurd transGen_loopSide_outer.1 h'⟩

/-- The loop read in the outer face: the exponent is `1` when the end is the lower end. -/
theorem isEndExponent_loopSide_outer_of_gt (h : h₁ < h₀) :
    IsEndExponent loopSide 0 0 h₀ h₁ n ↔ n = 1 := by
  refine ⟨fun hn => (hn.2.1 transGen_loopSide_outer.1).2 h, ?_⟩
  rintro rfl
  exact ⟨fun h' => absurd h' transGen_loopSide_outer.2,
    fun _ => ⟨fun h' => absurd h (not_lt.2 h'.le), fun _ => rfl⟩,
    fun _ h' => absurd transGen_loopSide_outer.1 h'⟩

/-- The two faces along the loop give one exponent.  An arc along the loop in the outer face and
the same arc in the folded triangle run in opposite directions, so the heights of the start and
of the end are exchanged. -/
theorem isEndExponent_loopSide_outer_iff_inner (hh : h₀ ≠ h₁) :
    IsEndExponent loopSide 0 0 h₀ h₁ n ↔ IsEndExponent loopSide 1 0 h₁ h₀ n := by
  rcases lt_or_gt_of_ne hh with h | h
  · rw [isEndExponent_loopSide_outer_of_lt h, isEndExponent_loopSide_inner_of_gt h]
  · rw [isEndExponent_loopSide_outer_of_gt h, isEndExponent_loopSide_inner_of_lt h]

/-- The folded edge joins the vertex of the loop to the puncture, which are different vertices:
the exponent is `0`. -/
theorem isEndExponent_loopSide_folded : IsEndExponent loopSide 1 1 h₀ h₁ n ↔ n = 0 :=
  isEndExponent_iff_of_not_transGen not_transGen_loopSide_folded.1 not_transGen_loopSide_folded.2

/-- The labelling of the annulus is that of an ideal triangulation, of the space made of two
ideal triangles glued by it: its boundary edges are the two circles, and each of its ideal
vertices lies on the boundary, as a marked point of a marked surface does. -/
theorem exists_idealTriangulation_annulusSide :
    ∃ T : Surface.IdealTriangulation (Surface.IdealRealization AnnulusTriangles.side)
        (Fin 2) (Fin 4),
      T.side = AnnulusTriangles.side ∧ (∀ e, T.IsBoundaryEdge e ↔ e = 2 ∨ e = 3) ∧
        ∀ v : T.Vertex, T.IsBoundaryVertex v := by
  have hb : ∀ e, (Surface.IdealTriangulation.ofSide AnnulusTriangles.side (by decide)
      (by unfold Surface.SideLeTwo; decide)).IsBoundaryEdge e ↔ e = 2 ∨ e = 3 := by
    intro e
    simp only [Surface.IdealTriangulation.IsBoundaryEdge, Surface.IdealTriangulation.ofSide,
      ExistsUnique]
    revert e
    decide
  refine ⟨_, rfl, hb, ?_⟩
  intro v
  induction v using Quot.ind with
  | _ p =>
    obtain ⟨f, k⟩ := p
    fin_cases f <;> fin_cases k
    · exact ⟨0, 0, (hb _).2 (Or.inl rfl), Or.inl rfl⟩
    · exact ⟨0, 0, (hb _).2 (Or.inl rfl), Or.inr rfl⟩
    · exact ⟨1, 1, (hb _).2 (Or.inr rfl), Or.inl (Quot.sound (r := Surface.CornerGlued _)
        (a := ((0 : Fin 2), (2 : Fin 3))) (b := ((1 : Fin 2), (1 : Fin 3)))
        (by simp only [Surface.CornerGlued, Surface.IdealTriangulation.ofSide,
           AnnulusTriangles.side]
            decide)).symm⟩
    · exact ⟨0, 0, (hb _).2 (Or.inl rfl), Or.inl (Quot.sound (r := Surface.CornerGlued _)
        (a := ((1 : Fin 2), (0 : Fin 3))) (b := ((0 : Fin 2), (0 : Fin 3)))
        (by simp only [Surface.CornerGlued, Surface.IdealTriangulation.ofSide,
           AnnulusTriangles.side]
            decide)).symm⟩
    · exact ⟨1, 1, (hb _).2 (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨1, 1, (hb _).2 (Or.inr rfl), Or.inr rfl⟩

/-- Around the marked point of each boundary circle of the annulus the corners follow each other
from the start of the circle to its end, through the other face, and no chain of glued corners
leads back: the start of the circle is clockwise to its end. -/
theorem transGen_annulusSide_circle {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 2 ∨ AnnulusTriangles.side f k = 3) :
    Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p) (f, k) (f, k + 1) ∧
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p)
          (f, k + 1) (f, k) := by
  have h00 : Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p)
      (0, 0) (0, 1) :=
    (Relation.TransGen.single (b := ((1 : Fin 2), (0 : Fin 3)))
      (by simp only [Surface.CornerGlued, AnnulusTriangles.side]; decide)).tail
      (by simp only [Surface.CornerGlued, AnnulusTriangles.side]; decide)
  have h11 : Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p)
      (1, 1) (1, 2) :=
    (Relation.TransGen.single (b := ((0 : Fin 2), (2 : Fin 3)))
      (by simp only [Surface.CornerGlued, AnnulusTriangles.side]; decide)).tail
      (by simp only [Surface.CornerGlued, AnnulusTriangles.side]; decide)
  have n00 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p) (0, 1)
      (0, 0) := by
    refine Surface.not_transGen_of_forall (fun x => x = (0, 1)) ?_ rfl (by decide)
    simp only [Surface.CornerGlued, AnnulusTriangles.side]
    decide
  have n11 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p) (1, 2)
      (1, 1) := by
    refine Surface.not_transGen_of_forall (fun x => x = (1, 2)) ?_ rfl (by decide)
    simp only [Surface.CornerGlued, AnnulusTriangles.side]
    decide
  fin_cases f <;> fin_cases k <;> first
    | exact ⟨h00, n00⟩
    | exact ⟨h11, n11⟩
    | exact absurd hk (by simp only [AnnulusTriangles.side]; decide)

/-- The two arcs of the annulus join the two marked points: no chain of glued corners joins the
ends of one of them, in either direction. -/
theorem not_transGen_annulusSide_arc {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 0 ∨ AnnulusTriangles.side f k = 1) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p)
        (f, k) (f, k + 1) ∧
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p)
          (f, k + 1) (f, k) := by
  -- the corners at the marked point of the circle `2`, and those at the marked point of `3`
  have hA : ∀ a b : Fin 2 × Fin 3, (a = (0, 0) ∨ a = (1, 0) ∨ a = (0, 1)) →
      ¬ (b = (0, 0) ∨ b = (1, 0) ∨ b = (0, 1)) →
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p) a b := by
    intro a b ha hb
    refine Surface.not_transGen_of_forall (fun x => x = (0, 0) ∨ x = (1, 0) ∨ x = (0, 1)) ?_ ha hb
    simp only [Surface.CornerGlued, AnnulusTriangles.side]
    decide
  have hB : ∀ a b : Fin 2 × Fin 3, (a = (1, 1) ∨ a = (0, 2) ∨ a = (1, 2)) →
      ¬ (b = (1, 1) ∨ b = (0, 2) ∨ b = (1, 2)) →
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued AnnulusTriangles.side q p) a b := by
    intro a b ha hb
    refine Surface.not_transGen_of_forall (fun x => x = (1, 1) ∨ x = (0, 2) ∨ x = (1, 2)) ?_ ha hb
    simp only [Surface.CornerGlued, AnnulusTriangles.side]
    decide
  fin_cases f <;> fin_cases k <;> first
    | exact absurd hk (by simp only [AnnulusTriangles.side]; decide)
    | exact ⟨hA _ _ (by decide) (by decide), hB _ _ (by decide) (by decide)⟩
    | exact ⟨hB _ _ (by decide) (by decide), hA _ _ (by decide) (by decide)⟩

/-- On the annulus with one marked point on each boundary circle, an arc along a boundary circle
has both ends at the marked point of the circle, and its start is clockwise to its end: the
exponent is `-1` when the start is the higher end and `1` when it is the lower. -/
theorem isEndExponent_annulusSide_circle {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 2 ∨ AnnulusTriangles.side f k = 3) (hh : h₀ ≠ h₁) :
    IsEndExponent AnnulusTriangles.side f k h₀ h₁ n ↔ n = if h₁ < h₀ then -1 else 1 := by
  obtain ⟨h1, h2⟩ := transGen_annulusSide_circle hk
  constructor
  · intro hn
    split_ifs with h
    · exact (hn.1 h1).1 h
    · exact (hn.1 h1).2 (lt_of_le_of_ne (not_lt.1 h) hh)
  · intro hn
    refine ⟨fun _ => ⟨fun h => ?_, fun h => ?_⟩, fun h => absurd h h2, fun h => absurd h1 h⟩
    · rw [hn, if_pos h]
    · rw [hn, if_neg (not_lt.2 h.le)]

/-- The two arcs of the annulus that join the two marked points have the exponent `0`. -/
theorem isEndExponent_annulusSide_arc {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 0 ∨ AnnulusTriangles.side f k = 1) :
    IsEndExponent AnnulusTriangles.side f k h₀ h₁ n ↔ n = 0 :=
  ⟨fun hn => hn.2.2 (not_transGen_annulusSide_arc hk).1 (not_transGen_annulusSide_arc hk).2,
    fun hn => ⟨fun h => absurd h (not_transGen_annulusSide_arc hk).1,
      fun h => absurd h (not_transGen_annulusSide_arc hk).2, fun _ _ => hn⟩⟩

end EndExponent

/-! ### The exponent of the simultaneous ends -/

section SimultaneousExponent

variable {f : F} {k : Fin 3} {h₀ h₁ : ℝ} {n m : ℤ}

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- When no chain of corners joins the two ends of a side, they are at different vertices. -/
theorem vertex_ne_of_not_transGen
    (h1 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k) (f, k + 1))
    (h2 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k + 1) (f, k)) :
    T.vertex f k ≠ T.vertex f (k + 1) := fun h =>
  ((T.vertex_eq_iff_transGen (a := (f, k)) (b := (f, k + 1))
    fun e => by simpa using congrArg Prod.snd e).1 h).elim h1 h2

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- When the two ends of a side are at different vertices, no chain of corners joins them. -/
theorem not_transGen_of_vertex_ne (h : T.vertex f k ≠ T.vertex f (k + 1)) :
    ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k) (f, k + 1) ∧
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k + 1) (f, k) := by
  have hne : (f, k) ≠ (f, k + 1) := fun e => by simpa using congrArg Prod.snd e
  exact ⟨fun h1 => h ((T.vertex_eq_iff_transGen hne).2 (Or.inl h1)),
    fun h1 => h ((T.vertex_eq_iff_transGen hne).2 (Or.inr h1))⟩

omit [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Every face contains a point. -/
theorem faceSet_nonempty (T : Surface.IdealTriangulation U F E) (f : F) :
    (T.faceSet f).Nonempty :=
  ⟨T.faceMap f ⟨![1 / 3, 1 / 3, 1 / 3], by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · fin_cases i <;> norm_num⟩, Set.mem_range_self _⟩

/-- A face is not both positively and negatively oriented for the surface. -/
theorem false_of_preservesAt_neg {o' : Manifold.Orientation (𝓡∂ 2) U}
    (hp : ∀ p ∈ T.faceSet f, o'.PreservesAt o Subtype.val p)
    (hm : ∀ p ∈ T.faceSet f, o'.PreservesAt (-o) Subtype.val p) : False := by
  obtain ⟨p, hpf⟩ := faceSet_nonempty T f
  exact Module.Ray.ne_neg_self _
    (((Manifold.Orientation.preservesAt_subtype_val_iff _ _ _).1 (hp p hpf)).symm.trans
      ((Manifold.Orientation.preservesAt_neg_subtype_val_iff _ _ _).1 (hm p hpf)))

/-- Between two different vertices there is nothing to reorder: the exponent is `0`, whatever
the orientations and the heights. -/
theorem isSimultaneousExponent_iff_of_not_transGen
    (h1 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k) (f, k + 1))
    (h2 : ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k + 1) (f, k)) :
    IsSimultaneousExponent o T f k h₀ h₁ n ↔ n = 0 := by
  refine ⟨?_, fun h => Or.inl ⟨Or.inl (vertex_ne_of_not_transGen h1 h2), h⟩⟩
  rintro (⟨-, h⟩ | ⟨-, o', -, ⟨-, h⟩ | ⟨-, h⟩⟩)
  · exact h
  · exact h.2.2 h1 h2
  · exact neg_eq_zero.1 (h.2.2 h1 h2)

/-- Two ends of one height lie over different marked points, and their exponent is `0`. -/
theorem isSimultaneousExponent_iff_of_eq (h : h₀ = h₁) :
    IsSimultaneousExponent o T f k h₀ h₁ n ↔ n = 0 :=
  ⟨fun hn => hn.elim (fun h' => h'.2) (fun h' => absurd h h'.1),
    fun hn => Or.inl ⟨Or.inr h, hn⟩⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The two ends of the arc of an edge that have one height lie over different components of
the set of marked points, so over different marked points. -/
theorem connectedComponentIn_ne_of_isSideArc {a : ℝ × ℝ → S × ℝ} (ha : IsSideArc T f k a)
    (h : (a (0, 0)).2 = (a (1, 0)).2) :
    connectedComponentIn ((U : Set S)ᶜ) (a (0, 0)).1 ≠
      connectedComponentIn ((U : Set S)ᶜ) (a (1, 0)).1 := by
  obtain ⟨c, ⟨⟨-, -, -, hinj, hbd, -⟩, -, -, hheight⟩, -⟩ := ha
  have hr0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have hr1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect :=
    ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  have hmem : ∀ p ∈ bandRect, a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => a) := fun p hp =>
    Or.inr (Set.mem_iUnion.2 ⟨0, p, hp, rfl⟩)
  intro hc
  have h1 := hheight _ (hmem _ hr0) _ (hmem _ hr1) ((hbd 0 _ hr0).2 (Or.inl rfl))
    ((hbd 0 _ hr1).2 (Or.inr rfl)) hc h
  exact zero_ne_one (congrArg Prod.fst (hinj 0 0 _ hr0 _ hr1 h1).2)

/-- In a smooth and positively oriented triangulation the corners are counterclockwise for the
surface: the exponent of the simultaneous ends is the exponent of the ends. -/
theorem isSimultaneousExponent_iff_of_isSmooth
    (hs : T.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) (hh : h₀ ≠ h₁) :
    IsSimultaneousExponent o T f k h₀ h₁ n ↔ IsEndExponent T.side f k h₀ h₁ n := by
  have hp : ∀ p ∈ T.faceSet f, (o.restrictOpens U).PreservesAt o Subtype.val p :=
    fun p _ => o.restrictOpens_preserves U p
  refine ⟨?_, fun h => Or.inr ⟨hh, _, hs, Or.inl ⟨hp, h⟩⟩⟩
  rintro (⟨h | h, rfl⟩ | ⟨-, o', hs', ⟨-, h⟩ | ⟨hm, -⟩⟩)
  · exact (isEndExponent_iff_of_not_transGen (not_transGen_of_vertex_ne h).1
      (not_transGen_of_vertex_ne h).2).2 rfl
  · exact absurd h hh
  · exact h
  · rw [Surface.IdealTriangulationSmoothSanity.eq_of_isSmooth hs' hs] at hm
    exact (false_of_preservesAt_neg hp hm).elim

/-- In a smooth and negatively oriented triangulation the corners are clockwise for the surface:
the exponent of the simultaneous ends is minus the exponent of the ends. -/
theorem isSimultaneousExponent_iff_of_isSmooth_neg
    (hs : T.IsSmooth (𝓡∂ 2) ((-o).restrictOpens U)) (hh : h₀ ≠ h₁) :
    IsSimultaneousExponent o T f k h₀ h₁ n ↔ IsEndExponent T.side f k h₀ h₁ (-n) := by
  have hm : ∀ p ∈ T.faceSet f, ((-o).restrictOpens U).PreservesAt (-o) Subtype.val p :=
    fun p _ => (-o).restrictOpens_preserves U p
  refine ⟨?_, fun h => Or.inr ⟨hh, _, hs, Or.inr ⟨hm, h⟩⟩⟩
  rintro (⟨h | h, rfl⟩ | ⟨-, o', hs', ⟨hp, -⟩ | ⟨-, h⟩⟩)
  · exact (isEndExponent_iff_of_not_transGen (not_transGen_of_vertex_ne h).1
      (not_transGen_of_vertex_ne h).2).2 neg_zero
  · exact absurd h hh
  · rw [Surface.IdealTriangulationSmoothSanity.eq_of_isSmooth hs' hs] at hp
    exact (false_of_preservesAt_neg hp hm).elim
  · exact h

/-- The exponent of the simultaneous ends depends on the heights only through their order. -/
theorem isSimultaneousExponent_unique_of_order {h₀' h₁' : ℝ}
    (hord : 0 < (h₀ - h₁) * (h₀' - h₁')) (h : IsSimultaneousExponent o T f k h₀ h₁ n)
    (h' : IsSimultaneousExponent o T f k h₀' h₁' m) : n = m := by
  have hne : h₀ ≠ h₁ ∧ h₀' ≠ h₁' := by
    constructor <;> rintro rfl <;> simp at hord
  by_cases hv : T.vertex f k = T.vertex f (k + 1)
  · obtain ⟨-, o₁, hs₁, b₁⟩ := h.resolve_left fun hl => hl.1.elim (fun e => e hv) hne.1
    obtain ⟨-, o₂, hs₂, b₂⟩ := h'.resolve_left fun hl => hl.1.elim (fun e => e hv) hne.2
    obtain rfl := Surface.IdealTriangulationSmoothSanity.eq_of_isSmooth hs₁ hs₂
    rcases b₁ with ⟨hp, e₁⟩ | ⟨hm, e₁⟩ <;> rcases b₂ with ⟨hp', e₂⟩ | ⟨hm', e₂⟩
    · exact isEndExponent_unique_of_order hord e₁ e₂
    · exact (false_of_preservesAt_neg hp hm').elim
    · exact (false_of_preservesAt_neg hp' hm).elim
    · exact neg_inj.1 (isEndExponent_unique_of_order hord e₁ e₂)
  · obtain ⟨n1, n2⟩ := not_transGen_of_vertex_ne hv
    rw [(isSimultaneousExponent_iff_of_not_transGen n1 n2).1 h,
      (isSimultaneousExponent_iff_of_not_transGen n1 n2).1 h']

/-- The exponent of the simultaneous ends is not a choice: there is at most one. -/
theorem isSimultaneousExponent_unique (h : IsSimultaneousExponent o T f k h₀ h₁ n)
    (h' : IsSimultaneousExponent o T f k h₀ h₁ m) : n = m := by
  by_cases hh : h₀ = h₁
  · rw [(isSimultaneousExponent_iff_of_eq hh).1 h, (isSimultaneousExponent_iff_of_eq hh).1 h']
  · exact isSimultaneousExponent_unique_of_order
      (mul_self_pos.2 (sub_ne_zero.2 hh)) h h'

/-- Whichever way a smooth triangulation is parametrised, there is an exponent of the
simultaneous ends, when the corners at the start of the side do not go round in a cycle: a face
is connected, so it is positively or negatively oriented for the surface. -/
theorem exists_isSimultaneousExponent {o' : Manifold.Orientation (𝓡∂ 2) U}
    (hs : T.IsSmooth (𝓡∂ 2) o')
    (hc : ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k) (f, k))
    (h₀ h₁ : ℝ) : ∃ n, IsSimultaneousExponent o T f k h₀ h₁ n := by
  by_cases hh : h₀ = h₁
  · exact ⟨0, (isSimultaneousExponent_iff_of_eq hh).2 rfl⟩
  obtain ⟨n, hn⟩ := exists_isEndExponent hc h₀ h₁
  have hcont : Continuous (T.faceMap f) :=
    T.toHomeomorph.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)
  have : PreconnectedSpace Surface.idealTriangle :=
    Subtype.preconnectedSpace Surface.convex_idealTriangle.isPreconnected
  rcases Manifold.Orientation.preservesAt_or_preservesAt_neg_of_isPreconnected o' o
    (isPreconnected_range hcont) with hp | hm
  · exact ⟨n, Or.inr ⟨hh, o', hs, Or.inl ⟨hp, hn⟩⟩⟩
  · exact ⟨-n, Or.inr ⟨hh, o', hs, Or.inr ⟨hm, by rwa [neg_neg]⟩⟩⟩

/-- Reversing the orientation of the surface exchanges clockwise and counterclockwise, and
changes the sign of the exponent. -/
theorem isSimultaneousExponent_neg :
    IsSimultaneousExponent (-o) T f k h₀ h₁ n ↔ IsSimultaneousExponent o T f k h₀ h₁ (-n) := by
  have hoo : -(-o) = o := Manifold.Orientation.ext fun p => neg_neg (o.toFun p)
  unfold IsSimultaneousExponent
  rw [hoo, neg_neg, neg_eq_zero]
  simp only [or_comm]

/-- The mirror image of a triangulation, with the arc run through backwards, gives the same
exponent. -/
theorem isSimultaneousExponent_mirrored (h : IsSimultaneousExponent o T f k h₀ h₁ n) :
    IsSimultaneousExponent o T.mirrored f (-k) h₁ h₀ n := by
  have e1 : ∀ i : Fin 3, 1 - -i = i + 1 := by decide
  have e2 : ∀ i : Fin 3, 1 - (-i + 1) = i := by decide
  have hend : ∀ {j : ℤ}, IsEndExponent T.side f k h₀ h₁ j →
      IsEndExponent T.mirrored.side f (-k) h₁ h₀ (-j) := by
    intro j hj
    obtain ⟨a1, a2, a3⟩ := isEndExponent_swap hj
    simp only [IsEndExponent, T.transGen_mirrored_iff, e1, e2]
    exact ⟨a1, a2, a3⟩
  rcases h with ⟨hv | hv, hn⟩ | ⟨hh, o', hs, hb⟩
  · refine Or.inl ⟨Or.inl fun he => hv ?_, hn⟩
    rw [T.vertex_mirrored_eq_iff, e1, e2] at he
    exact he.symm
  · exact Or.inl ⟨Or.inr hv.symm, hn⟩
  · have hface : T.mirrored.faceSet f = T.faceSet f := by
      ext p
      refine ⟨fun ⟨x, hx⟩ => ⟨Surface.IdealTriangulation.mirror x, hx⟩,
        fun ⟨x, hx⟩ => ⟨Surface.IdealTriangulation.mirror x, ?_⟩⟩
      rw [Surface.IdealTriangulation.mirrored_faceMap, Surface.IdealTriangulation.mirror_mirror]
      exact hx
    refine Or.inr ⟨hh.symm, -o', hs.mirrored, ?_⟩
    rw [hface]
    rcases hb with ⟨hp, he⟩ | ⟨hm, he⟩
    · refine Or.inr ⟨fun p hp' => ?_, hend he⟩
      have h2 := (Manifold.Orientation.preservesAt_subtype_val_iff _ _ _).1 (hp p hp')
      exact (Manifold.Orientation.preservesAt_neg_subtype_val_iff _ _ _).2 (congrArg Neg.neg h2)
    · refine Or.inl ⟨fun p hp' => ?_, ?_⟩
      · have h2 := (Manifold.Orientation.preservesAt_neg_subtype_val_iff _ _ _).1 (hm p hp')
        exact (Manifold.Orientation.preservesAt_subtype_val_iff _ _ _).2
          ((congrArg Neg.neg h2).trans (neg_neg ((o.restrictOpens U).toFun p)))
      · simpa only [neg_neg] using hend he

end SimultaneousExponent

/-! ### The class of an edge -/

/-- An edge that has a class is a side of a face. -/
theorem isEdgeClass_exists_side (h : IsEdgeClass o v T e x) : ∃ f k, T.side f k = e := by
  obtain ⟨-, f, k, -, -, -, hside, -⟩ := h
  exact ⟨f, k, hside⟩

/-- The marked points of a surface on which an edge has a class lie on the boundary of the
surface, as the marked points of a marked surface do. -/
theorem compl_subset_boundary_of_isEdgeClass (h : IsEdgeClass o v T e x) :
    (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S :=
  h.1

/-- With a marked point in the interior of the surface no element is the class of an edge: the
skein algebra does not see such a point, and an arc around it can be a trivial arc. -/
theorem not_isEdgeClass_of_mem_interior {p : S} (hp : p ∉ U) (hint : p ∈ (𝓡∂ 2).interior S) :
    ¬ IsEdgeClass o v T e x := fun h =>
  (ModelWithCorners.disjoint_interior_boundary (I := 𝓡∂ 2) (M := S)).le_bot ⟨hint, h.1 hp⟩

/-- On a surface without boundary no element is the class of an edge: a marked surface has its
marked points on the boundary, where the arcs of its edges end. -/
theorem not_isEdgeClass_of_boundaryless [BoundarylessManifold (𝓡∂ 2) S] :
    ¬ IsEdgeClass o v T e x := by
  rintro ⟨-, -, -, -, a, -, -, ⟨-, hparam, -⟩, -⟩
  have hb : a (0, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) :=
    (hparam.1.2.2.2.2.1 0 (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩).2
      (Or.inl rfl)
  rw [ModelWithCorners.boundary_of_boundaryless_right,
    ModelWithCorners.Boundaryless.boundary_eq_empty] at hb
  exact hb.1

/-- The class of an edge is a power of `v` times the class of a tangle. -/
theorem isEdgeClass_exists_smul_mk (h : IsEdgeClass o v T e x) :
    ∃ (A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)) (n : ℤ),
      x = ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A := by
  obtain ⟨-, -, -, A, -, n, -, -, -, hx, -⟩ := h
  exact ⟨A, n, hx⟩

/-- When no chain of glued corners joins the two ends of a side that lies on the edge, so that
the edge has its ends at two different vertices, the class of the edge is the class of a tangle:
there is no power of `v`. -/
theorem isEdgeClass_exists_eq_mk_of_side
    (hT : ∀ (f : F) (k : Fin 3), T.side f k = e →
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k) (f, k + 1) ∧
        ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k + 1) (f, k))
    (h : IsEdgeClass o v T e x) :
    ∃ A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ), x = mk o ((U : Set S)ᶜ) R (v ^ 2) A := by
  obtain ⟨-, f, k, A, a, n, hside, -, -, hx, hexp⟩ := h
  refine ⟨A, ?_⟩
  rw [hx, (isSimultaneousExponent_iff_of_not_transGen (hT f k hside).1 (hT f k hside).2).1 hexp,
    zpow_zero, Units.val_one, one_smul]

/-- When no two corners of one face are joined by a chain of glued corners, so that the three
vertices of every face are different, the class of an edge is the class of a tangle: there is no
power of `v`. -/
theorem isEdgeClass_exists_eq_mk
    (hT : ∀ (f : F) (k l : Fin 3),
      ¬ Relation.TransGen (fun p q => Surface.CornerGlued T.side q p) (f, k) (f, l))
    (h : IsEdgeClass o v T e x) :
    ∃ A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ), x = mk o ((U : Set S)ᶜ) R (v ^ 2) A :=
  isEdgeClass_exists_eq_mk_of_side (fun f k _ => ⟨hT f k (k + 1), hT f (k + 1) k⟩) h

/-- A power of `v` is taken only in a smooth triangulation: the class of an edge is the class of
a tangle, or the two ends of the edge lie at one marked point and the triangulation is smooth for
one of the orientations of the complement of the marked points. -/
theorem isEdgeClass_exists_eq_mk_or_isSmooth (h : IsEdgeClass o v T e x) :
    (∃ A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ), x = mk o ((U : Set S)ᶜ) R (v ^ 2) A) ∨
      ∃ o' : Manifold.Orientation (𝓡∂ 2) U, T.IsSmooth (𝓡∂ 2) o' := by
  obtain ⟨-, f, k, A, -, n, -, -, -, hx, ⟨-, hn⟩ | ⟨-, o', hs, -⟩⟩ := h
  · exact Or.inl ⟨A, by rw [hx, hn, zpow_zero, Units.val_one, one_smul]⟩
  · exact Or.inr ⟨o', hs⟩

/-- An arc along a side of a face has a class, when the marked points lie on the boundary: for
the exponent `n` of its simultaneous ends, `v ^ n` times the class of the tangle whose band is
the arc is a class of the side in the skein algebra. -/
theorem exists_isEdgeClass_of_isSideArc {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ} {n : ℤ}
    (hU : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    (ha : IsSideArc T f k a)
    (hn : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n) :
    ∃ A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ),
      A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
        IsEdgeClass o v T (T.side f k) (((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A) := by
  obtain ⟨c, hparam, hrest⟩ := ha
  exact ⟨⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a),
      bandEnds (fun _ : Fin 1 => a) (fun _ _ => ())),
      ⟨0, 1, _, _, fun _ _ => (), hparam, rfl, rfl⟩⟩, rfl,
    hU, f, k, _, a, n, rfl, ⟨c, hparam, hrest⟩, rfl, rfl, hn⟩

/-- The class of an edge is determined by the band that represents it.  Two tangles whose set of
points is the band `a` are equal, and two exponents of the simultaneous ends of `a` are equal:
the two candidates for the class of the edge agree. -/
theorem smul_mk_eq_of_band {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    {A A' : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)} {n n' : ℤ}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hA' : A'.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hn : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n)
    (hn' : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n') :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ n' : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A' := by
  rw [isSimultaneousExponent_unique hn hn', StatedTangle.ext_of_fst_eq (hA.trans hA'.symm)]

/-- The class of an edge depends on the arc that represents it only through its isotopy class
and the order of the heights of its two ends.  For two isotopic tangles, and two pairs of
heights in the same order, the exponents of the ends are equal and the two candidates for the
class of the edge agree. -/
theorem smul_mk_eq_of_isotopic {f : F} {k : Fin 3}
    {A A' : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)} {h₀ h₁ h₀' h₁' : ℝ} {n n' : ℤ}
    (hiso : A.IsotopicB A') (hord : 0 < (h₀ - h₁) * (h₀' - h₁'))
    (hn : IsSimultaneousExponent o T f k h₀ h₁ n)
    (hn' : IsSimultaneousExponent o T f k h₀' h₁' n') :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ n' : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A' := by
  rw [isSimultaneousExponent_unique_of_order hord hn hn']
  unfold mk
  rw [Quot.sound hiso]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The arc of an edge does not cross itself: the middle line of an arc along a side of a face
passes through each point of the surface at most once between its two ends, so that a band
whose middle line crosses over itself is not an arc of an edge. -/
theorem injOn_fst_of_isSideArc {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    (h : IsSideArc T f k a) : Set.InjOn (fun t : ℝ => (a (t, 0)).1) (Set.Ioo 0 1) := by
  obtain ⟨c, -, hface, hinj, -⟩ := h
  have hz : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  intro t ht t' ht' heq
  have e : (T.faceMap f (c t) : S) = T.faceMap f (c t') :=
    ((hface t ht).2 0 hz).symm.trans (Eq.trans heq ((hface t' ht').2 0 hz))
  exact hinj ht ht' (T.eq_of_faceMap_eq_of_pos (hface t ht).1 (Subtype.ext e)).2

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- An arc along a side of a face is a vertical band: each of its rulings lies over one point of
the surface. -/
theorem fst_eq_of_isSideArc {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ} (h : IsSideArc T f k a)
    {p : ℝ × ℝ} (hp : p ∈ bandRect) : (a p).1 = (a (p.1, 0)).1 := by
  obtain ⟨c, hparam, hface, -⟩ := h
  have hz : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨t, s⟩ := p
  obtain ⟨⟨ht0, ht1⟩, hs⟩ := hp
  change (a (t, s)).1 = (a (t, 0)).1
  rcases ht0.eq_or_lt with rfl | ht0
  · exact (hparam.2.1 0 0 (by simp) s hs).2
  rcases ht1.eq_or_lt with rfl | ht1
  · exact (hparam.2.1 0 1 (by simp) s hs).2
  · rw [(hface t ⟨ht0, ht1⟩).2 s hs, (hface t ⟨ht0, ht1⟩).2 0 hz]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The middle line of an arc along a side of a face whose two ends lie over different marked
points passes through each point of the surface at most once, its two ends included. -/
theorem injOn_fst_Icc_of_isSideArc {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    (h : IsSideArc T f k a) (hne : (a (0, 0)).1 ≠ (a (1, 0)).1) :
    Set.InjOn (fun t : ℝ => (a (t, 0)).1) (Set.Icc 0 1) := by
  have hinj := injOn_fst_of_isSideArc h
  obtain ⟨c, hparam, hface, -⟩ := h
  have hz : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hin : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (a (t, 0)).1 ∈ (U : Set S) := fun t ht => by
    rw [(hface t ht).2 0 hz]
    exact (T.faceMap f (c t)).2
  have h0 : (a (0, 0)).1 ∈ ((U : Set S)ᶜ) := (hparam.2.1 0 0 (by simp) 0 hz).1
  have h1 : (a (1, 0)).1 ∈ ((U : Set S)ᶜ) := (hparam.2.1 0 1 (by simp) 0 hz).1
  have key : ∀ t ∈ Set.Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht => by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    rcases ht.2.eq_or_lt with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr ⟨h, h'⟩)
  intro t ht t' ht' heq
  change (a (t, 0)).1 = (a (t', 0)).1 at heq
  rcases key t ht with rfl | rfl | hI <;> rcases key t' ht' with rfl | rfl | hI'
  · rfl
  · exact absurd heq hne
  · exact absurd (heq ▸ hin t' hI') h0
  · exact absurd heq.symm hne
  · rfl
  · exact absurd (heq ▸ hin t' hI') h1
  · exact absurd (heq ▸ hin t hI) h0
  · exact absurd (heq ▸ hin t hI) h1
  · exact hinj hI hI' heq

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The ends of an arc along a side of a face lie over the two vertices of the side.  If the map
of the face extends to a continuous map `g` of the closed triangle into the surface, the arc
along the side `k` starts over the image of the vertex `k` and ends over the image of the vertex
`k + 1`. -/
theorem fst_end_of_isSideArc [T2Space S] {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    (h : IsSideArc T f k a) {g : stdSimplex ℝ (Fin 3) → S} (hg : Continuous g)
    (hfg : ∀ x : Surface.idealTriangle, (T.faceMap f x : S) = g (Surface.toSimplex x)) :
    (a (0, 0)).1 = g (stdSimplex.vertex k) ∧ (a (1, 0)).1 = g (stdSimplex.vertex (k + 1)) := by
  obtain ⟨c, hparam, hface, -, h0, h1⟩ := h
  have hcont : ContinuousOn a bandRect := (hparam.1.2.1 0).continuousOn
  -- the vertices of the closed triangle
  let V : Fin 3 → stdSimplex ℝ (Fin 3) := fun j => ⟨Pi.single j 1, single_mem_stdSimplex ℝ j⟩
  -- a curve of the triangle one of whose coordinates tends to `1` tends to the vertex
  have hvert : ∀ (l : Filter ℝ) (j : Fin 3),
      Filter.Tendsto (fun t => (c t : Fin 3 → ℝ) j) l (𝓝 1) →
        Filter.Tendsto (fun t => Surface.toSimplex (c t)) l (𝓝 (V j)) := by
    intro l j hj
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    by_cases hi : i = j
    · subst hi
      simpa [V, Surface.toSimplex] using hj
    · have hz : Filter.Tendsto (fun t => 1 - (c t : Fin 3 → ℝ) j) l (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hj
      have e : (V j).1 i = 0 := by simp [V, hi]
      change Filter.Tendsto _ l (𝓝 ((V j).1 i))
      rw [e]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
        (fun t => (c t).2.1.1 i) (fun t => ?_)
      have hs : ∑ m, (c t : Fin 3 → ℝ) m = 1 := (c t).2.1.2
      have hnn := (c t).2.1.1
      rw [Fin.sum_univ_three] at hs
      change (c t : Fin 3 → ℝ) i ≤ 1 - (c t : Fin 3 → ℝ) j
      fin_cases i <;> fin_cases j <;> simp at hi ⊢ <;> linarith [hnn 0, hnn 1, hnn 2]
  -- the point of the surface under the band
  have hfst : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (a (t, 0)).1 = g (Surface.toSimplex (c t)) := by
    intro t ht
    rw [(hface t ht).2 0 ⟨by norm_num, by norm_num⟩, hfg]
  have hz : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have ho : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  have hIoo0 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hIoo1 : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
  have hmap : ∀ (l : Filter ℝ) (t₀ : ℝ), (t₀, (0 : ℝ)) ∈ bandRect → l ≤ 𝓝 t₀ →
      Set.Ioo (0 : ℝ) 1 ∈ l →
      Filter.Tendsto (fun t => (a (t, 0)).1) l (𝓝 (a (t₀, 0)).1) := by
    intro l t₀ hmem hl hIoo
    have h2 : Filter.Tendsto (fun t : ℝ => (t, (0 : ℝ))) l (𝓝[bandRect] (t₀, 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Continuous.prodMk_left (0 : ℝ)).tendsto t₀ |>.mono_left hl) ?_
      filter_upwards [hIoo] with t ht
      exact ⟨⟨ht.1.le, ht.2.le⟩, ⟨by norm_num, by norm_num⟩⟩
    exact (continuous_fst.tendsto _).comp ((hcont _ hmem).tendsto.comp h2)
  constructor
  · refine tendsto_nhds_unique (hmap _ 0 hz nhdsWithin_le_nhds hIoo0) ?_
    refine ((hg.tendsto _).comp (hvert _ k h0)).congr' ?_
    filter_upwards [hIoo0] with t ht
    exact (hfst t ht).symm
  · refine tendsto_nhds_unique (hmap _ 1 ho nhdsWithin_le_nhds hIoo1) ?_
    refine ((hg.tendsto _).comp (hvert _ (k + 1) h1)).congr' ?_
    filter_upwards [hIoo1] with t ht
    exact (hfst t ht).symm

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The mirror image of a triangulation, in which every triangle is read through the reflection
that exchanges its vertices `0` and `1`, has the same arcs run through backwards: an arc along
the side `k` of a face, run through from its end to its start, is an arc along the side `-k` of
the mirrored face. -/
theorem isSideArc_mirrored {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ} (h : IsSideArc T f k a) :
    IsSideArc T.mirrored f (-k) (fun p : ℝ × ℝ => a (1 - p.1, p.2)) := by
  obtain ⟨c, hparam, hface, hinj, h0, h1⟩ := h
  have hflip : ∀ t ∈ Set.Ioo (0 : ℝ) 1, 1 - t ∈ Set.Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hGT : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝 0) (𝓝 (1 - 0)) :=
        (continuous_const.sub continuous_id).tendsto 0
      rw [sub_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_lt_self (1 : ℝ) (Set.mem_Ioi.1 ht)
  have hLT : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h : Filter.Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto 1
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.2 (Set.mem_Iio.1 ht)
  have e2 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k) = k + 1 := by decide
  have e3 : ∀ k : Fin 3, Equiv.swap (0 : Fin 3) 1 (-k + 1) = k := by decide
  refine ⟨fun t => Surface.IdealTriangulation.mirror (c (1 - t)), isTangleParam_reverse hparam,
    fun t ht => ⟨fun i => ?_, fun s hs => ?_⟩, ?_, ?_, ?_⟩
  · rw [Surface.IdealTriangulation.mirror_apply]
    exact (hface _ (hflip t ht)).1 _
  · rw [Surface.IdealTriangulation.mirrored_faceMap, Surface.IdealTriangulation.mirror_mirror]
    exact (hface _ (hflip t ht)).2 s hs
  · intro t ht t' ht' heq
    have h' := hinj (hflip t ht) (hflip t' ht')
      (Surface.IdealTriangulation.mirror.injective heq)
    linarith
  · have h := h1.comp hGT
    refine h.congr fun t => ?_
    change (c (1 - t) : Fin 3 → ℝ) (k + 1) = (c (1 - t) : Fin 3 → ℝ) (Equiv.swap 0 1 (-k))
    rw [e2]
  · have h := h0.comp hLT
    refine h.congr fun t => ?_
    change (c (1 - t) : Fin 3 → ℝ) k = (c (1 - t) : Fin 3 → ℝ) (Equiv.swap 0 1 (-k + 1))
    rw [e3]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Conversely an arc along the side `k` of a face of the mirror image of a triangulation, run
through backwards, is an arc along the side `-k` of the face of the triangulation itself. -/
theorem isSideArc_of_mirrored {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    (h : IsSideArc T.mirrored f k a) :
    IsSideArc T f (-k) (fun p : ℝ × ℝ => a (1 - p.1, p.2)) := by
  have h2 := isSideArc_mirrored h
  unfold IsSideArc at h2 ⊢
  simpa only [Surface.IdealTriangulation.mirrored_faceMap,
    Surface.IdealTriangulation.mirror_mirror] using h2

/-- An edge class is a class for the mirror image of the triangulation. -/
theorem isEdgeClass_mirrored (h : IsEdgeClass o v T e x) : IsEdgeClass o v T.mirrored e x := by
  obtain ⟨hb, f, k, A, a, n, hside, ha, hA, hx, hexp⟩ := h
  refine ⟨hb, f, -k, A, fun p : ℝ × ℝ => a (1 - p.1, p.2), n, ?_, isSideArc_mirrored ha, ?_,
    hx, ?_⟩
  · rw [Surface.IdealTriangulation.mirrored_side, neg_neg, hside]
  · exact hA.trans (congrArg (fun B => bandSet (fun i : Fin 0 => i.elim0) ∪ B)
      (arcBandSet_reverse (fun _ : Fin 1 => a)).symm)
  · simpa only [sub_zero, sub_self] using isSimultaneousExponent_mirrored hexp

/-- **The class of an edge does not depend on the way the faces are parametrised.**  The mirror
image of a triangulation, in which every face lists its corners in the opposite order, has the
same classes of edges, also those that carry a power of `v`. -/
theorem isEdgeClass_mirrored_iff : IsEdgeClass o v T.mirrored e x ↔ IsEdgeClass o v T e x := by
  refine ⟨fun h => ?_, isEdgeClass_mirrored⟩
  have h2 := isEdgeClass_mirrored h
  have hside : T.mirrored.mirrored.side = T.side := by
    funext f k
    simp
  have hface : T.mirrored.mirrored.faceMap = T.faceMap := by
    funext f y
    simp
  obtain ⟨hb, f, k, A, a, n, hs, ⟨c, hp, hf, hrest⟩, hA, hx, hexp⟩ := h2
  refine ⟨hb, f, k, A, a, n, by rw [← hside]; exact hs,
    ⟨c, hp, fun t ht => ⟨(hf t ht).1, fun s hs => by rw [← hface]; exact (hf t ht).2 s hs⟩,
      hrest⟩, hA, hx, ?_⟩
  rcases hexp with ⟨hv | hv, hn⟩ | ⟨hh, o', hsm, hb'⟩
  · refine Or.inl ⟨Or.inl fun he => hv ?_, hn⟩
    have e : ∀ i : Fin 3, 1 - (1 - i) = i := by decide
    rw [Surface.IdealTriangulation.vertex_mirrored_eq_iff,
      Surface.IdealTriangulation.vertex_mirrored_eq_iff, e, e]
    exact he
  · exact Or.inl ⟨Or.inr hv, hn⟩
  · refine Or.inr ⟨hh, o', ?_, ?_⟩
    · unfold Surface.IdealTriangulation.IsSmooth at hsm ⊢
      simpa only [hface] using hsm
    · unfold Surface.IdealTriangulation.faceSet at hb' ⊢
      rw [hside, hface] at hb'
      exact hb'

/-- The two ends of the arc of an edge lie over marked points: a surface without marked points
has no class of an edge. -/
theorem not_isEdgeClass_of_compl_eq_empty (hU : (U : Set S)ᶜ = ∅) : ¬ IsEdgeClass o v T e x := by
  rintro ⟨-, -, -, -, a, -, -, ⟨-, hparam, -⟩, -⟩
  have h1 := (hparam.2.1 0 0 (Set.mem_insert _ _) 0 (by norm_num)).1
  rw [hU] at h1
  exact h1

/-! ### The choices in any surface -/

/-- **Every edge of a smooth triangulation has a class.**  On any surface, for a triangulation
that is smooth with either handedness and an arc along a side whose start is at an end of a
boundary edge, as every vertex of a marked surface is, some element is the class of the edge. -/
theorem exists_isEdgeClass_of_isBoundaryVertex {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    {o' : Manifold.Orientation (𝓡∂ 2) U} (hU : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    (hs : T.IsSmooth (𝓡∂ 2) o') (hb : T.IsBoundaryVertex (T.vertex f k))
    (ha : IsSideArc T f k a) :
    ∃ x : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2), IsEdgeClass o v T (T.side f k) x := by
  obtain ⟨n, hn⟩ := exists_isSimultaneousExponent (o := o) (f := f) (k := k) hs
    (T.not_transGen_cornerGlued_self hb) (a (0, 0)).2 (a (1, 0)).2
  obtain ⟨A, -, hA⟩ := exists_isEdgeClass_of_isSideArc (v := v) hU ha hn
  exact ⟨_, hA⟩

/-- The map `Φ` of the plane is a chart of the two corners of the side `k` of the face `f` that
extends this face. -/
structure IsFaceChart (T : Surface.IdealTriangulation U F E) (f : F) (k : Fin 3)
    (Φ : EuclideanSpace ℝ (Fin 2) → S) : Prop where
  isCornerPairChart : Skein.IsCornerPairChart Φ Surface.openPlaneTriangle (Surface.planeVertex k)
    (Surface.planeVertex (k + 1))
  eq_faceMap : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ Surface.openPlaneTriangle),
    Φ p = T.faceMap f ⟨Surface.planeToTriangle p, Surface.planeToTriangle_mem_of_pos hp⟩

/-- The tangle `A` is an arc `a` along the side `k` of the face `f`, and `n` is the exponent of its
two ends. -/
structure IsSideTangle (o : Manifold.Orientation (𝓡∂ 2) S) (T : Surface.IdealTriangulation U F E)
    (f : F) (k : Fin 3) (a : ℝ × ℝ → S × ℝ) (A : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ))
    (n : ℤ) : Prop where
  isSideArc : IsSideArc T f k a
  eq : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)
  exponent : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n

/-- **The arc is not a choice.**  On any Hausdorff surface, let the face `f` extend to a chart of
the two corners of its side `k`, which may have one image.  Any two arcs along that side, whatever
their shape, width and heights, give one element, their powers of `v` included, as soon as their
ends are in the same order of heights when they lie at one marked point. -/
theorem smul_mk_eq_of_isSideArc_of_cornerPairChart [T2Space S] {f : F} {k : Fin 3}
    {a a' : ℝ × ℝ → S × ℝ} {A A' : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)} {n n' : ℤ}
    {Φ : EuclideanSpace ℝ (Fin 2) → S} (hΦ : IsFaceChart T f k Φ)
    (hord : connectedComponentIn ((U : Set S)ᶜ) (Φ (Surface.planeVertex k)) =
          connectedComponentIn ((U : Set S)ᶜ) (Φ (Surface.planeVertex (k + 1))) ∨
        T.vertex f k = T.vertex f (k + 1) →
      0 < ((a (0, 0)).2 - (a (1, 0)).2) * ((a' (0, 0)).2 - (a' (1, 0)).2))
    (h : IsSideTangle o T f k a A n) (h' : IsSideTangle o T f k a' A' n') :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ n' : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A' := by
  obtain ⟨h, hA, hn⟩ := h
  obtain ⟨h', hA', hn'⟩ := h'
  rw [h.mk_eq h' hΦ.1 hΦ.2 (fun hc => hord (Or.inl hc)) o (v ^ 2) hA hA']
  suffices n = n' by rw [this]
  by_cases hv : T.vertex f k = T.vertex f (k + 1)
  · exact isSimultaneousExponent_unique_of_order (hord (Or.inr hv)) hn hn'
  · obtain ⟨n1, n2⟩ := not_transGen_of_vertex_ne hv
    rw [(isSimultaneousExponent_iff_of_not_transGen n1 n2).1 hn,
      (isSimultaneousExponent_iff_of_not_transGen n1 n2).1 hn']

/-- **An edge between two marked points has one class.**  On any Hausdorff surface, an edge that
is one side of one face, as a boundary edge is, with its two ends at different marked points and
the face extending to a chart of the two corners, has at most one class. -/
theorem eq_of_isEdgeClass_of_cornerPairChart [T2Space S] {f : F} {k : Fin 3}
    {Φ : EuclideanSpace ℝ (Fin 2) → S}
    (hside : ∀ f' k', T.side f' k' = e → f' = f ∧ k' = k)
    (hΦ : Skein.IsCornerPairChart Φ Surface.openPlaneTriangle (Surface.planeVertex k)
      (Surface.planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ Surface.openPlaneTriangle),
      Φ p = T.faceMap f ⟨Surface.planeToTriangle p, Surface.planeToTriangle_mem_of_pos hp⟩)
    (hmarks : connectedComponentIn ((U : Set S)ᶜ) (Φ (Surface.planeVertex k)) ≠
      connectedComponentIn ((U : Set S)ᶜ) (Φ (Surface.planeVertex (k + 1))))
    (hvertex : T.vertex f k ≠ T.vertex f (k + 1))
    {x y : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)}
    (hx : IsEdgeClass o v T e x) (hy : IsEdgeClass o v T e y) : x = y := by
  obtain ⟨-, f₁, k₁, A, a, n, hs₁, ha, hA, rfl, hn⟩ := hx
  obtain ⟨-, f₂, k₂, A', a', n', hs₂, ha', hA', rfl, hn'⟩ := hy
  obtain ⟨rfl, rfl⟩ := hside f₁ k₁ hs₁
  obtain ⟨rfl, rfl⟩ := hside f₂ k₂ hs₂
  exact smul_mk_eq_of_isSideArc_of_cornerPairChart ⟨hΦ, hext⟩
    (fun h => h.elim (absurd · hmarks) (absurd · hvertex)) ⟨ha, hA, hn⟩ ⟨ha', hA', hn'⟩

/-- **Neither the arc nor the order of its ends is a choice.**  On a compact Hausdorff surface
with finitely many marked points, all on the boundary, any two arcs along one side of a face
that is a chart of the two corners give one element, whatever their shape and whichever of their
ends is the higher: this is Muller's boundary skein relation. -/
theorem smul_mk_eq_of_isSideArc_any_heights [CompactSpace S] [T2Space S]
    (hfin : ((U : Set S)ᶜ).Finite) (hU : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {f : F} {k : Fin 3} {a a' : ℝ × ℝ → S × ℝ} {A A' : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)}
    {n n' : ℤ} {Φ : EuclideanSpace ℝ (Fin 2) → S} (hΦ : IsFaceChart T f k Φ)
    (h : IsSideTangle o T f k a A n) (h' : IsSideTangle o T f k a' A' n') :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ n' : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A' :=
  smul_mk_eq_of_cornerPairChart hfin hU hΦ.1 hΦ.2 h.1 h'.1 h.2 h'.2 h.3 h'.3 v

/-- **Exactly one class for a boundary edge of a compact marked surface.**  An edge that is one
side of one face, loop or not, has exactly one class when that face is a chart of its two
corners. -/
theorem existsUnique_isEdgeClass_of_side_unique [CompactSpace S] [T2Space S]
    (hfin : ((U : Set S)ᶜ).Finite) (hU : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {o' : Manifold.Orientation (𝓡∂ 2) U} (hs : T.IsSmooth (𝓡∂ 2) o') {f : F} {k : Fin 3}
    {Φ : EuclideanSpace ℝ (Fin 2) → S}
    (hside : T.side f k = e) (honly : ∀ f' k', T.side f' k' = e → f' = f ∧ k' = k)
    (hΦ : Skein.IsCornerPairChart Φ Surface.openPlaneTriangle (Surface.planeVertex k)
      (Surface.planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ Surface.openPlaneTriangle),
      Φ p = T.faceMap f ⟨Surface.planeToTriangle p, Surface.planeToTriangle_mem_of_pos hp⟩)
    (hP : Φ (Surface.planeVertex k) ∉ U) (hQ : Φ (Surface.planeVertex (k + 1)) ∉ U) :
    ∃! x, IsEdgeClass o v T e x := by
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  obtain ⟨a, ha, -, -⟩ := IsSideArc.exists_heights hΦ hext hP hQ (σ := 3) (by norm_num)
  obtain ⟨x, hx⟩ := exists_isEdgeClass_of_isBoundaryVertex (o := o) (v := v) hU hs
    (T.isBoundaryVertex_of_vertexPoint_mem_boundary hfin hPU hPeq hPlim (hU (hPU (f, k)))) ha
  exact ⟨x, hside ▸ hx, fun y hy => eq_of_cornerPairChart hfin hΦ hext honly hy (hside ▸ hx)⟩

/-- **An inner edge: either face, one class.**  In a compact surface with finitely many marked
points, an edge each of whose sides extends to a chart of the open side with its two corners has
at most one class, whichever of its faces the arc is pushed into. -/
theorem eq_of_isEdgeClass_of_sideChart [CompactSpace S] [T2Space S]
    (hfin : ((U : Set S)ᶜ).Finite)
    (hchart : ∀ f k, T.side f k = e → ∃ Φ : EuclideanSpace ℝ (Fin 2) → S,
      Skein.IsCornerPairChart Φ
        (Surface.openPlaneTriangle ∪ {p | Surface.OnPlaneSide k p}) (Surface.planeVertex k)
        (Surface.planeVertex (k + 1)) ∧
      ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : Surface.planeToTriangle p ∈ Surface.idealTriangle),
        Φ p = T.faceMap f ⟨Surface.planeToTriangle p, hp⟩)
    {y : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : IsEdgeClass o v T e x)
    (hy : IsEdgeClass o v T e y) : x = y :=
  eq_of_sideChart hfin hchart hx hy

/-- **Exactly one class for every edge.**  On a compact surface with finitely many marked points
on its boundary, let each side of a face of a smooth triangulation extend to a chart of its two
corners, and of the open side too when the edge is inner.  Then every edge has exactly one
class, whatever face, arc and heights are used. -/
theorem existsUnique_isEdgeClass [CompactSpace S] [T2Space S]
    (hfin : ((U : Set S)ᶜ).Finite) (hU : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {o' : Manifold.Orientation (𝓡∂ 2) U} (hs : T.IsSmooth (𝓡∂ 2) o')
    (hcorner : ∀ f k, ∃ Φ : EuclideanSpace ℝ (Fin 2) → S,
      Skein.IsCornerPairChart Φ Surface.openPlaneTriangle (Surface.planeVertex k)
        (Surface.planeVertex (k + 1)) ∧
      Φ (Surface.planeVertex k) ∉ U ∧ Φ (Surface.planeVertex (k + 1)) ∉ U ∧
      (∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : Surface.planeToTriangle p ∈ Surface.idealTriangle),
        Φ p = T.faceMap f ⟨Surface.planeToTriangle p, hp⟩) ∧
      (¬ T.IsBoundaryEdge (T.side f k) → Skein.IsCornerPairChart Φ
        (Surface.openPlaneTriangle ∪ {p | Surface.OnPlaneSide k p}) (Surface.planeVertex k)
        (Surface.planeVertex (k + 1))))
    (e : E) : ∃! x, IsEdgeClass o v T e x := by
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  obtain ⟨Φ, hΦ, hP, hQ, hΦf, -⟩ := hcorner f k
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  obtain ⟨a, ha, -, -⟩ := IsSideArc.exists_heights (T := T) hΦ
    (fun p hp => hΦf p (Surface.planeToTriangle_mem_of_pos hp)) hP hQ (σ := 3) (by norm_num)
  obtain ⟨x, hx⟩ := exists_isEdgeClass_of_isBoundaryVertex (o := o) (v := v) hU hs
    (T.isBoundaryVertex_of_vertexPoint_mem_boundary hfin hPU hPeq hPlim (hU (hPU (f, k)))) ha
  refine ⟨x, hx, fun y hy => ?_⟩
  by_cases he : T.IsBoundaryEdge (T.side f k)
  · obtain ⟨p, -, hp⟩ := he
    have honly : ∀ g l, T.side g l = T.side f k → g = f ∧ l = k := fun g l h =>
      Prod.ext_iff.1 ((hp (g, l) h).trans (hp (f, k) rfl).symm)
    exact eq_of_cornerPairChart hfin hΦ
      (fun p hp => hΦf p (Surface.planeToTriangle_mem_of_pos hp)) honly hy hx
  · refine eq_of_sideChart hfin (fun g l h => ?_) hy hx
    obtain ⟨Ψ, -, -, -, hΨg, hΨ⟩ := hcorner g l
    exact ⟨Ψ, hΨ (h ▸ he), hΨg⟩

/-- The band of the U-turn is an arc of the marked half-plane along the side `0` of its triangle:
it runs through the triangle from one marked point to the other. -/
theorem isSideArc_uTurn (h₀ h₁ : ℝ) (hh : 1 < |h₀ - h₁|) :
    IsSideArc triangulation () 0
      (verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2)) :=
  ⟨MarkedHalfPlane.lift, isTangleParam_uTurn_opens hh,
    fun _ ht => ⟨lift_pos ht, fun s _ => verticalBand_uTurn_fst _ _ ht s⟩, injOn_lift,
    tendsto_lift_zero, tendsto_lift_one⟩

/-- No band is an arc of the marked half-plane along the side `1` or the side `2` of its
triangle: these sides run to the vertex at infinity, where no tangle arrives. -/
theorem not_isSideArc_halfPlane {k : Fin 3} (hk : k ≠ 0)
    (a : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ) : ¬ IsSideArc triangulation () k a := by
  rintro ⟨c, hparam, hface, -, h0, h1⟩
  have h := not_tendsto_two_of_band (hparam.1.2.1 0).continuousOn
    fun t ht => (hface t ht).2 0 ⟨by norm_num, by norm_num⟩
  fin_cases k
  · exact hk rfl
  · exact h.1 h1
  · exact h.2 h0

/-- The two marked points of the half-plane lie on its boundary line. -/
theorem compl_opens_subset_boundary :
    ((opens : Set (EuclideanHalfSpace 2))ᶜ) ⊆ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
  rw [compl_opens]
  exact marks_subset_boundary

/-- The class of the U-turn is the class of the edge `0` of the triangulation of the marked
half-plane by one ideal triangle: the two ends of the edge are at different marked points, and
no power of `v` appears. -/
theorem isEdgeClass_uTurn {R : Type*} [CommRing R] (v : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) (h₀ h₁ : ℝ)
    (hh : 1 < |h₀ - h₁|) :
    IsEdgeClass o v triangulation 0
      (mk o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2) (uTurnOpens h₀ h₁ hh)) :=
  ⟨compl_opens_subset_boundary, (), 0, uTurnOpens h₀ h₁ hh,
    verticalBand (arch id) (fun t => h₀ + (h₁ - h₀) * t) (1 / 2),
    0, rfl, isSideArc_uTurn h₀ h₁ hh, rfl, by simp,
    Or.inl ⟨Or.inl (vertex_ne_of_not_transGen (not_transGen_cornerGlued _ _)
      (not_transGen_cornerGlued _ _)), rfl⟩⟩

/-- Every class of the edge between the two marked points of the half-plane is the class of a
tangle: the two ends of the edge are at different marked points, so no power of `v` appears. -/
theorem exists_eq_mk_of_isEdgeClass_zero {R : Type*} [CommRing R] (v : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (x : MullerSkein o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2))
    (h : IsEdgeClass o v triangulation 0 x) :
    ∃ A : MarkedTangle (𝓡∂ 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ),
      x = mk o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2) A :=
  isEdgeClass_exists_eq_mk (fun _ _ _ => not_transGen_cornerGlued _ _) h

/-- The edge `1` of the triangulation of the marked half-plane, a ray of the boundary line from
a marked point to infinity, has no class in the skein algebra: no tangle arrives at the vertex
at infinity. -/
theorem not_isEdgeClass_one {R : Type*} [CommRing R] (v : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (x : MullerSkein o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2)) :
    ¬ IsEdgeClass o v triangulation 1 x := by
  rintro ⟨-, f, k, A, a, n, hside, ⟨c, hparam, hface, -, -, h1⟩, -⟩
  obtain rfl : k = 1 := hside
  exact (not_tendsto_two_of_band (hparam.1.2.1 0).continuousOn
    fun t ht => (hface t ht).2 0 ⟨by norm_num, by norm_num⟩).1 h1

/-- The edge `2`, the other ray of the boundary line, has no class either: no tangle leaves the
vertex at infinity. -/
theorem not_isEdgeClass_two {R : Type*} [CommRing R] (v : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2))
    (x : MullerSkein o ((opens : Set (EuclideanHalfSpace 2))ᶜ) R (v ^ 2)) :
    ¬ IsEdgeClass o v triangulation 2 x := by
  rintro ⟨-, f, k, A, a, n, hside, ⟨c, hparam, hface, -, h0, -⟩, -⟩
  obtain rfl : k = 2 := hside
  exact (not_tendsto_two_of_band (hparam.1.2.1 0).continuousOn
    fun t ht => (hface t ht).2 0 ⟨by norm_num, by norm_num⟩).2 h0

/-- The vertical band over the chord from the marked point `k` to the marked point `k + 1` of
the disc with three marked points is an arc of the marked disc along the side `k` of its
triangle. -/
theorem isSideArc_arc (k : Fin 3) :
    IsSideArc Surface.MarkedDisc.triangulation () k
      (verticalBand (MarkedDisc.arc k) (fun t => 3 * t) 1) :=
  ⟨MarkedDisc.lift k, MarkedDisc.isTangleParam_arc k,
    fun _ ht => ⟨MarkedDisc.lift_pos k ht,
      fun s _ => MarkedDisc.verticalBand_arc_fst k _ _ ht s⟩,
    MarkedDisc.injOn_lift k, MarkedDisc.tendsto_lift_zero k, MarkedDisc.tendsto_lift_one k⟩

/-- The three marked points of the disc lie on its boundary circle. -/
theorem compl_disc_subset_boundary :
    ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ⊆
      (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
  rw [Surface.MarkedDisc.compl_opens]
  exact Surface.MarkedDisc.marks_subset_boundary

/-- The disc with three marked points on its boundary circle is triangulated by one ideal
triangle.  The class of the vertical band over the chord from the marked point `k` to the marked
point `k + 1` is the class of the edge `k`: the three vertices of the triangle are different
marked points, and no power of `v` appears. -/
theorem isEdgeClass_arc {R : Type*} [CommRing R] (v : Rˣ) (k : Fin 3) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k
      (mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedDisc.arcTangleOpens k)) :=
  ⟨compl_disc_subset_boundary, (), k, MarkedDisc.arcTangleOpens k,
    verticalBand (MarkedDisc.arc k) (fun t => 3 * t) 1, 0, rfl, isSideArc_arc k, rfl,
    by simp, Or.inl ⟨Or.inl (vertex_ne_of_not_transGen (MarkedDisc.not_transGen_cornerGlued _ _)
      (MarkedDisc.not_transGen_cornerGlued _ _)), rfl⟩⟩

/-- Every class of an edge of the triangulated disc is the class of a tangle: the two ends of
each edge are at different marked points, so no power of `v` appears. -/
theorem exists_eq_mk_of_isEdgeClass_disc {R : Type*} [CommRing R] (v : Rˣ) (k : Fin 3)
    (x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2))
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k
      x) :
    ∃ A : MarkedTangle (𝓡∂ 2) ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ),
      x = mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A :=
  isEdgeClass_exists_eq_mk (fun _ _ _ => MarkedDisc.not_transGen_cornerGlued _ _) h

/-- On the disc with three marked points the class of an edge through a vertical band over its
chord does not depend on the band: whatever the height function and the width, the tangle of
the band has the class of the band of the test `isEdgeClass_arc`. -/
theorem mk_eq_mk_arcTangleOpens_of_isSideArc {R : Type*} [CommRing R] (v : Rˣ) (k : Fin 3)
    {η : ℝ → ℝ} {r : ℝ}
    {A : MarkedTangle (𝓡∂ 2) ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ)}
    (ha : IsSideArc Surface.MarkedDisc.triangulation () k
      (verticalBand (MarkedDisc.arc k) η r))
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand (MarkedDisc.arc k) η r)) :
    mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A =
      mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedDisc.arcTangleOpens k) := by
  obtain ⟨-, hparam, -⟩ := ha
  rw [StatedTangle.ext_of_fst_eq (T' := arcTangle hparam () ()) hA]
  exact MarkedDisc.mk_arcTangle_arc R (v ^ 2) k (VerticalArcTangle.halfWidth_pos hparam) hparam

/-- Muller's boundary skein relation on the disc with three marked points, for the classes of
two edges.  The chords `0` and `1` both end at the marked point `1`, where the end of the chord
`1` is clockwise to the end of the chord `0`.  In the product `x₁ * x₀` of their classes the
chord `1` lies above, so the clockwise end is the higher one; in `x₀ * x₁` it is the lower one.
Then `v⁻¹` times the product with the clockwise end higher is `v` times the product with the
clockwise end lower: both are Muller's class of the two chords with simultaneous ends.  This is
the rule by which the class of one arc with both ends at one marked point takes its power of
`v`. -/
theorem isEdgeClass_arc_and_smul_mul {R : Type*} [CommRing R] (v : Rˣ) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation 0
        (mk (Manifold.ClosedBall.orientation 2)
          ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
          (MarkedDisc.arcTangleOpens 0)) ∧
      IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation 1
        (mk (Manifold.ClosedBall.orientation 2)
          ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
          (MarkedDisc.arcTangleOpens 1)) ∧
      ((v⁻¹ : Rˣ) : R) •
          (mk (Manifold.ClosedBall.orientation 2)
              ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
              (MarkedDisc.arcTangleOpens 1) *
            mk (Manifold.ClosedBall.orientation 2)
              ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
              (MarkedDisc.arcTangleOpens 0)) =
        (v : R) •
          (mk (Manifold.ClosedBall.orientation 2)
              ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
              (MarkedDisc.arcTangleOpens 0) *
            mk (Manifold.ClosedBall.orientation 2)
              ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
              (MarkedDisc.arcTangleOpens 1)) := by
  refine ⟨isEdgeClass_arc v 0, isEdgeClass_arc v 1, ?_⟩
  rw [MarkedDisc.mk_arc_one_mul_mk_arc_zero R (v ^ 2), smul_smul]
  congr 1
  rw [← Units.val_mul, pow_two, ← mul_assoc, inv_mul_cancel, one_mul]

/-! ### The classes of the edges of the disc are not zero -/

/-- The start of an arc of the disc with three marked points along the side `k` of its triangle
lies over the image of the vertex `k`, and its end over the image of the vertex `k + 1`: the two
ends lie over different marked points. -/
theorem fst_ne_of_isSideArc_disc {k : Fin 3} {a : ℝ × ℝ → Manifold.ClosedBall 2 × ℝ}
    (h : IsSideArc Surface.MarkedDisc.triangulation () k a) : (a (0, 0)).1 ≠ (a (1, 0)).1 := by
  obtain ⟨e0, e1⟩ := fst_end_of_isSideArc h Surface.MarkedDisc.continuous_toDisc fun y => by
    rw [Surface.MarkedDisc.triangulation_faceMap, Surface.MarkedDisc.toOpens_coe]
  rw [e0, e1]
  intro heq
  have h3 := congrArg (fun x : stdSimplex ℝ (Fin 3) => (x : Fin 3 → ℝ) k)
    (Surface.MarkedDisc.injective_toDisc heq)
  have hk : k + 1 ≠ k := by fin_cases k <;> decide
  simp [hk.symm] at h3

/-- The disc with three marked points has finitely many marked points. -/
theorem finite_compl_disc :
    ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ).Finite := by
  rw [Surface.MarkedDisc.compl_opens]
  refine Set.Finite.of_finite_image ((Set.toFinite {!₂[(1 : ℝ), 0], !₂[-(3 / 5), 4 / 5],
    !₂[-(3 / 5), -(4 / 5)]}).subset ?_) fun x _ y _ h => Manifold.ClosedBall.ext h
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    right
    ext i
    fin_cases i <;> simp [h0, h1]

/-- The three marked points of the disc form a totally disconnected set. -/
theorem isTotallyDisconnected_marks : IsTotallyDisconnected Surface.MarkedDisc.marks := by
  rw [← Surface.MarkedDisc.compl_opens]
  exact isTotallyDisconnected_of_image Manifold.ClosedBall.continuous_val.continuousOn
    (fun x y h => Manifold.ClosedBall.ext h)
    (finite_compl_disc.image _).countable.isTotallyDisconnected

/-- A tangle of the disc with three marked points whose band is an arc along a side of the
triangle has one end over each of two different marked points. -/
theorem hasSimpleEnds_of_isSideArc_disc {k : Fin 3} {a : ℝ × ℝ → Manifold.ClosedBall 2 × ℝ}
    (h : IsSideArc Surface.MarkedDisc.triangulation () k a)
    {A : MarkedTangle (𝓡∂ 2) ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) :
    A.HasSimpleEnds := by
  have hne := fst_ne_of_isSideArc_disc h
  obtain ⟨-, hparam, -⟩ := h
  obtain rfl : A = arcTangle hparam () () := StatedTangle.ext_of_fst_eq hA
  refine (StatedTangle.hasSimpleEnds_iff (σ := fun _ b => bif b then () else ()) hparam rfl).2 ?_
  rintro ⟨j, b⟩ ⟨j', b'⟩ hcc
  obtain rfl : j = j' := Subsingleton.elim _ _
  have hm : ∀ b : Bool, (a (endParam b, 0)).1 ∈
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) := fun b =>
    (hparam.2.1 0 (endParam b) (endParam_mem b) 0 ⟨by norm_num, by norm_num⟩).1
  have key : (a (endParam b, 0)).1 = (a (endParam b', 0)).1 := by
    have h1 : (a (endParam b', 0)).1 ∈ connectedComponentIn
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) (a (endParam b, 0)).1 :=
      hcc ▸ mem_connectedComponentIn (hm b')
    have h0 := mem_connectedComponentIn (hm b)
    have hsub := connectedComponentIn_subset
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) (a (endParam b, 0)).1
    rw [Surface.MarkedDisc.compl_opens] at hsub h0 h1
    exact isTotallyDisconnected_marks _ hsub isPreconnected_connectedComponentIn h0 h1
  cases b <;> cases b'
  · rfl
  · exact absurd (by simpa [endParam] using key) hne
  · exact absurd (by simpa [endParam] using key.symm) hne
  · rfl

section SimpleEnds

variable {R : Type*} [CommRing R] (v : Rˣ)
  (hq : ((v ^ 2 : Rˣ) : R) + (((v ^ 2)⁻¹ : Rˣ) : R) = 1)

include hq in
/-- When `q + q⁻¹ = 1` for `q = v ^ 2`, the skein module of a marked surface has a linear
functional that sends the class of a tangle to `1` if the tangle has at most one end over each
marked point, and to `0` otherwise.  On the disc with three marked points it takes the value `1`
at every class of an edge: the class is the class of one arc between two different marked
points, whatever the face, the arc and the heights. -/
theorem simpleEndsFunctional_of_isEdgeClass_disc (k : Fin 3)
    {x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)}
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k
      x) :
    simpleEndsFunctional (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) hq x = 1 := by
  obtain ⟨-, ⟨⟩, k', A, a, n, -, harc, hA, hx, hexp⟩ := h
  have hn : n = 0 := (isSimultaneousExponent_iff_of_not_transGen
    (MarkedDisc.not_transGen_cornerGlued _ _) (MarkedDisc.not_transGen_cornerGlued _ _)).1 hexp
  subst hn
  rw [hx, zpow_zero, Units.val_one, one_smul, simpleEndsFunctional_mk,
    if_pos (hasSimpleEnds_of_isSideArc_disc harc hA)]

include hq in
/-- When `q + q⁻¹ = 1` over a nontrivial ring, no class of an edge of the disc with three marked
points is zero. -/
theorem ne_zero_of_isEdgeClass_disc [Nontrivial R] (k : Fin 3)
    {x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)}
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k
      x) : x ≠ 0 := by
  intro h0
  have h1 := simpleEndsFunctional_of_isEdgeClass_disc v hq k h
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

include hq in
/-- When `q + q⁻¹ = 1`, a multiple `c • x` of a class `x` of an edge of the disc with three
marked points is a class of this edge only for `c = 1`: the relation between an edge and its
class does not admit the other multiples of a class. -/
theorem eq_one_of_isEdgeClass_disc_smul (k : Fin 3) (c : R)
    {x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)}
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k
      x)
    (hc : IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k
      (c • x)) : c = 1 := by
  have h1 := simpleEndsFunctional_of_isEdgeClass_disc v hq k h
  have h2 := simpleEndsFunctional_of_isEdgeClass_disc v hq k hc
  rw [map_smul, h1, smul_eq_mul, mul_one] at h2
  exact h2

end SimpleEnds

/-- Over the integers modulo `13` at `v = 2`, where `q = v ^ 2 = 4` is a primitive sixth root of
unity and `q + q⁻¹ = 1`, the zero element is not a class of an edge of the disc with three
marked points. -/
theorem not_isEdgeClass_disc_zero (k : Fin 3) :
    ¬ IsEdgeClass (Manifold.ClosedBall.orientation 2)
      (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ) Surface.MarkedDisc.triangulation k 0 := by
  have : Fact (1 < 13) := ⟨by norm_num⟩
  intro h
  exact ne_zero_of_isEdgeClass_disc _ (by decide) k h rfl

/-! ### Muller's ring of coefficients -/

section Laurent

open scoped LaurentPolynomial

/-- The variable `T` of the Laurent polynomials is a unit: `T * T⁻¹ = 1`. -/
theorem T_mul_inv :
    (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * LaurentPolynomial.T (-1) = 1 := by
  rw [← LaurentPolynomial.T_add]
  rfl

/-- The variable `T` of the Laurent polynomials is a unit: `T⁻¹ * T = 1`. -/
theorem T_inv_mul :
    (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1 := by
  rw [← LaurentPolynomial.T_add]
  rfl

/-- Muller's own setting: the coefficients are the Laurent polynomials in a square root of `q`
with integer coefficients, here `ℤ[T;T⁻¹]` with `v` the variable `T` and `q = T ^ 2`, and the
marked points lie on the boundary of the surface.  On the disc with three marked points the
class of the chord from the marked point `k` to the marked point `k + 1` is the class of the
edge `k`. -/
theorem isEdgeClass_arc_laurent (k : Fin 3) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2)
      (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ : ℤ[T;T⁻¹]ˣ)
      Surface.MarkedDisc.triangulation k
      (mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
        ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
          ℤ[T;T⁻¹]ˣ) ^ 2) (MarkedDisc.arcTangleOpens k)) :=
  isEdgeClass_arc _ k

/-- Muller's boundary skein relation over his ring of coefficients `ℤ[T;T⁻¹]`, with `q = T ^ 2`:
for the classes `x₀` and `x₁` of the chords `0` and `1` of the disc with three marked points,
which share the marked point `1`, `T⁻¹ • (x₁ * x₀) = T • (x₀ * x₁)`. -/
theorem laurent_smul_mul_arc :
    (LaurentPolynomial.T (-1) : ℤ[T;T⁻¹]) •
        (mk (Manifold.ClosedBall.orientation 2)
            ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
            ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
              ℤ[T;T⁻¹]ˣ) ^ 2) (MarkedDisc.arcTangleOpens 1) *
          mk (Manifold.ClosedBall.orientation 2)
            ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
            ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
              ℤ[T;T⁻¹]ˣ) ^ 2) (MarkedDisc.arcTangleOpens 0)) =
      (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) •
        (mk (Manifold.ClosedBall.orientation 2)
            ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
            ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
              ℤ[T;T⁻¹]ˣ) ^ 2) (MarkedDisc.arcTangleOpens 0) *
          mk (Manifold.ClosedBall.orientation 2)
            ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
            ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
              ℤ[T;T⁻¹]ˣ) ^ 2) (MarkedDisc.arcTangleOpens 1)) :=
  (isEdgeClass_arc_and_smul_mul
    (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ : ℤ[T;T⁻¹]ˣ)).2.2

/-- The homomorphism from Muller's ring of coefficients `ℤ[T;T⁻¹]` to the integers modulo `13`
that sends the variable `T` to `2` sends `q = T ^ 2` to `4`, a primitive sixth root of unity. -/
theorem laurent_eval_q :
    LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 13)) (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ)
        (((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
          ℤ[T;T⁻¹]ˣ) ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (((⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ) ^ 2 : (ZMod 13)ˣ) : ZMod 13) := by
  rw [Units.val_pow_eq_pow_val, LaurentPolynomial.T_pow, LaurentPolynomial.eval₂_T]
  rfl

/-- Over Muller's ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`: change the coefficients along
the homomorphism to the integers modulo `13` that sends `T` to `2`, and apply the functional of
simple ends, which exists there as `4 + 4⁻¹ = 1`.  The result is `1` at every class of an edge
of the disc with three marked points, whatever the face, the arc and the heights. -/
theorem simpleEndsFunctional_baseChange_of_isEdgeClass_disc_laurent (k : Fin 3)
    {x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
      ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
        ℤ[T;T⁻¹]ˣ) ^ 2)}
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2)
      (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ : ℤ[T;T⁻¹]ˣ)
      Surface.MarkedDisc.triangulation k x) :
    simpleEndsFunctional (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ)
      (q := (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ) ^ 2) (by decide)
      (baseChange (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ)
        (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 13))
          (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ)) laurent_eval_q x) = 1 := by
  obtain ⟨-, ⟨⟩, k', A, a, n, -, harc, hA, hx, hexp⟩ := h
  have hn : n = 0 := (isSimultaneousExponent_iff_of_not_transGen
    (MarkedDisc.not_transGen_cornerGlued _ _) (MarkedDisc.not_transGen_cornerGlued _ _)).1 hexp
  subst hn
  rw [hx, zpow_zero, Units.val_one, one_smul, baseChange_mk, simpleEndsFunctional_mk,
    if_pos (hasSimpleEnds_of_isSideArc_disc harc hA)]

/-- Over Muller's ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`, no class of an edge of the disc
with three marked points is zero. -/
theorem ne_zero_of_isEdgeClass_disc_laurent (k : Fin 3)
    {x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
      ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
        ℤ[T;T⁻¹]ˣ) ^ 2)}
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2)
      (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ : ℤ[T;T⁻¹]ˣ)
      Surface.MarkedDisc.triangulation k x) :
    x ≠ 0 := by
  intro h0
  have h1 := simpleEndsFunctional_baseChange_of_isEdgeClass_disc_laurent k h
  rw [h0, map_zero, map_zero] at h1
  exact absurd h1 (by decide)

/-- Over Muller's ring of coefficients `ℤ[T;T⁻¹]`, with `v = T`, the multiple `T • x` of a class
`x` of an edge of the disc with three marked points is not a class of this edge: a power of `v`
in front of the class of an arc cannot be added or left out. -/
theorem not_isEdgeClass_disc_laurent_smul (k : Fin 3)
    {x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) ℤ[T;T⁻¹]
      ((⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ :
        ℤ[T;T⁻¹]ˣ) ^ 2)}
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2)
      (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ : ℤ[T;T⁻¹]ˣ)
      Surface.MarkedDisc.triangulation k x) :
    ¬ IsEdgeClass (Manifold.ClosedBall.orientation 2)
      (⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1), T_mul_inv, T_inv_mul⟩ : ℤ[T;T⁻¹]ˣ)
      Surface.MarkedDisc.triangulation k ((LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) • x) := by
  intro hc
  have h1 := simpleEndsFunctional_baseChange_of_isEdgeClass_disc_laurent k h
  have h2 := simpleEndsFunctional_baseChange_of_isEdgeClass_disc_laurent k hc
  have h3 : LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 13))
      (⟨2, 7, by decide, by decide⟩ : (ZMod 13)ˣ) (LaurentPolynomial.T 1) = 2 :=
    (LaurentPolynomial.eval₂_T _ _ 1).trans (by rw [zpow_one])
  rw [map_smulₛₗ, map_smul, h1, h3, smul_eq_mul, mul_one] at h2
  exact absurd h2 (by decide)

end Laurent

/-! ### The disc with four marked points -/

/-- The disc with four marked points on its boundary circle is cut by a diameter into two ideal
triangles.  Each of its five edges is an arc of the marked disc: for a boundary edge the band
over the chord between its ends, pushed into the triangle next to it, and for the diameter the
band over a curve next to it in the first triangle. -/
theorem isSideArc_square (e : Fin 5) :
    IsSideArc Surface.MarkedSquare.triangulation (MarkedSquare.edgeFace e)
      (MarkedSquare.edgeSide e) (verticalBand (MarkedSquare.arc e) (fun t => 3 * t) 1) :=
  ⟨MarkedSquare.lift e, MarkedSquare.isTangleParam_arc e,
    fun _ ht => ⟨MarkedSquare.lift_pos e ht,
      fun s _ => MarkedSquare.verticalBand_arc_fst e _ _ ht s⟩,
    MarkedSquare.injOn_lift e, MarkedSquare.tendsto_lift_zero e, MarkedSquare.tendsto_lift_one e⟩

/-- The four marked points of the disc lie on its boundary circle. -/
theorem compl_square_subset_boundary :
    ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) ⊆
      (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
  rw [Surface.MarkedSquare.compl_opens]
  exact Surface.MarkedSquare.marks_subset_boundary

/-- Each of the five edges of the disc with four marked points, cut by a diameter, has a class:
the class of the band over its chord, or over the curve next to the diameter; the two ends of
every edge are at different marked points, so no power of `v` appears. -/
theorem isEdgeClass_square {R : Type*} [CommRing R] (v : Rˣ) (e : Fin 5) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.triangulation e
      (mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedSquare.arcTangleOpens e)) :=
  ⟨compl_square_subset_boundary, MarkedSquare.edgeFace e, MarkedSquare.edgeSide e,
    MarkedSquare.arcTangleOpens e,
    verticalBand (MarkedSquare.arc e) (fun t => 3 * t) 1, 0, MarkedSquare.side_edgeFace e,
    isSideArc_square e, rfl, by simp,
    Or.inl ⟨Or.inl (vertex_ne_of_not_transGen (MarkedSquare.not_transGen_cornerGlued _ _).1
      (MarkedSquare.not_transGen_cornerGlued _ _).2), rfl⟩⟩

/-- The same disc cut by the other diameter.  Each of the five edges is again an arc of the
marked disc: for a boundary edge the band over the same chord as before, now read in a triangle
of the new triangulation, and for the new diameter the band over the curve
`t ↦ (2 t - 1, t (1 - t))` next to it. -/
theorem isSideArc_squareFlip (e : Fin 5) :
    IsSideArc Surface.MarkedSquare.flipTriangulation (MarkedSquare.flipEdgeFace e)
      (MarkedSquare.flipEdgeSide e) (verticalBand (MarkedSquare.flipArc e) (fun t => 3 * t) 1) :=
  ⟨MarkedSquare.flipLift e, MarkedSquare.isTangleParam_flipArc e,
    fun _ ht => ⟨MarkedSquare.flipLift_pos e ht,
      fun s _ => MarkedSquare.verticalBand_flipArc_fst e _ _ ht s⟩,
    MarkedSquare.injOn_flipLift e, MarkedSquare.tendsto_flipLift_zero e,
    MarkedSquare.tendsto_flipLift_one e⟩

/-- Each of the five edges of the disc cut by the other diameter has a class: the class of the
band over its chord, or over the curve next to the new diameter. -/
theorem isEdgeClass_squareFlip {R : Type*} [CommRing R] (v : Rˣ) (e : Fin 5) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.flipTriangulation e
      (mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedSquare.flipArcTangleOpens e)) :=
  ⟨compl_square_subset_boundary, MarkedSquare.flipEdgeFace e, MarkedSquare.flipEdgeSide e,
    MarkedSquare.flipArcTangleOpens e,
    verticalBand (MarkedSquare.flipArc e) (fun t => 3 * t) 1, 0,
    MarkedSquare.side_flipEdgeFace e, isSideArc_squareFlip e, rfl, by simp,
    Or.inl ⟨Or.inl (vertex_ne_of_not_transGen (MarkedSquare.not_transGen_cornerGlued_flip _ _).1
      (MarkedSquare.not_transGen_cornerGlued_flip _ _).2), rfl⟩⟩

/-- A boundary edge of the disc with four marked points keeps its class when the diameter is
exchanged: the class of its chord is a class of the edge in both triangulations. -/
theorem isEdgeClass_square_and_squareFlip {R : Type*} [CommRing R] (v : Rˣ) {e : Fin 5}
    (he : e ≠ 0) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.triangulation e
        (mk (Manifold.ClosedBall.orientation 2)
          ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
          (MarkedSquare.arcTangleOpens e)) ∧
      IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.flipTriangulation e
        (mk (Manifold.ClosedBall.orientation 2)
          ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
          (MarkedSquare.arcTangleOpens e)) :=
  ⟨isEdgeClass_square v e,
    MarkedSquare.flipArcTangleOpens_of_ne_zero he ▸ isEdgeClass_squareFlip v e⟩

/-- Every class of an edge of the disc with four marked points, cut by either diameter, is the
class of a tangle: the three corners of each triangle are at different marked points, so the
two ends of an edge are never at one marked point and no power of `v` appears. -/
theorem exists_eq_mk_of_isEdgeClass_square {R : Type*} [CommRing R] (v : Rˣ) (e : Fin 5)
    (x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2))
    (h : IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.triangulation e
        x ∨
      IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.flipTriangulation e
        x) :
    ∃ A : MarkedTangle (𝓡∂ 2) ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ),
      x = mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A :=
  h.elim
    (isEdgeClass_exists_eq_mk_of_side fun f k _ => MarkedSquare.not_transGen_cornerGlued f k)
    (isEdgeClass_exists_eq_mk_of_side fun f k _ => MarkedSquare.not_transGen_cornerGlued_flip f k)

/-! ### One class for each edge of a triangulated disc -/

/-- **Two arcs of a marked disc with the same ends have the same class.**  Let the closed disc
have finitely many marked points.  Two arcs along sides of faces, of one or of two ideal
triangulations of the complement of the marked points, which join the same two different marked
points, in either direction, give the same element of the skein module: the class of an edge of
a triangulated polygon does not depend on the arc, nor on the face in which the arc is taken. -/
theorem mk_eq_mk_of_isSideArc_closedBall {R : Type*} [CommRing R]
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (q : Rˣ)
    {U : TopologicalSpace.Opens (Manifold.ClosedBall 2)} {F E F' E' : Type*}
    {T : Surface.IdealTriangulation U F E} {T' : Surface.IdealTriangulation U F' E'}
    {f : F} {k : Fin 3} {f' : F'} {k' : Fin 3} {a a' : ℝ × ℝ → Manifold.ClosedBall 2 × ℝ}
    (hfin : ((U : Set (Manifold.ClosedBall 2))ᶜ).Finite)
    (h : IsSideArc T f k a) (h' : IsSideArc T' f' k' a') (hne : (a (0, 0)).1 ≠ (a (1, 0)).1)
    (hends : (a (0, 0)).1 = (a' (0, 0)).1 ∧ (a (1, 0)).1 = (a' (1, 0)).1 ∨
      (a (0, 0)).1 = (a' (1, 0)).1 ∧ (a (1, 0)).1 = (a' (0, 0)).1)
    {A A' : MarkedTangle (𝓡∂ 2) ((U : Set (Manifold.ClosedBall 2))ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hA' : A'.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a')) :
    mk o ((U : Set (Manifold.ClosedBall 2))ᶜ) R q A =
      mk o ((U : Set (Manifold.ClosedBall 2))ᶜ) R q A' := by
  have hz : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the two ends lie in different components of the set of marked points
  have hc : connectedComponentIn ((U : Set (Manifold.ClosedBall 2))ᶜ) (a (0, 0)).1 ≠
      connectedComponentIn ((U : Set (Manifold.ClosedBall 2))ᶜ) (a (1, 0)).1 := by
    intro hcc
    obtain ⟨-, hparam, -⟩ := h
    have m0 : (a (0, 0)).1 ∈ ((U : Set (Manifold.ClosedBall 2))ᶜ) :=
      (hparam.2.1 0 0 (by simp) 0 hz).1
    have m1 : (a (1, 0)).1 ∈ ((U : Set (Manifold.ClosedBall 2))ᶜ) :=
      (hparam.2.1 0 1 (by simp) 0 hz).1
    have h1 : (a (1, 0)).1 ∈ connectedComponentIn ((U : Set (Manifold.ClosedBall 2))ᶜ)
        (a (0, 0)).1 := hcc ▸ mem_connectedComponentIn m1
    have htd : IsTotallyDisconnected ((U : Set (Manifold.ClosedBall 2))ᶜ) :=
      isTotallyDisconnected_of_image Manifold.ClosedBall.continuous_val.continuousOn
        (fun x y h => Manifold.ClosedBall.ext h) (hfin.image _).countable.isTotallyDisconnected
    exact hne (htd _ (connectedComponentIn_subset _ _)
      isPreconnected_connectedComponentIn (mem_connectedComponentIn m0) h1)
  -- the case of two arcs in the same direction
  have key : ∀ {F' E' : Type _} {T' : Surface.IdealTriangulation U F' E'} {f' : F'} {k' : Fin 3}
      {a' : ℝ × ℝ → Manifold.ClosedBall 2 × ℝ}, IsSideArc T' f' k' a' →
      (a (0, 0)).1 = (a' (0, 0)).1 → (a (1, 0)).1 = (a' (1, 0)).1 →
      ∀ {A' : MarkedTangle (𝓡∂ 2) ((U : Set (Manifold.ClosedBall 2))ᶜ)},
        A'.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a') →
        mk o ((U : Set (Manifold.ClosedBall 2))ᶜ) R q A =
          mk o ((U : Set (Manifold.ClosedBall 2))ᶜ) R q A' := by
    intro F' E' T' f' k' a' h' e0 e1 A' hA'
    have hv := fun p hp => fst_eq_of_isSideArc h (p := p) hp
    have hv' := fun p hp => fst_eq_of_isSideArc h' (p := p) hp
    have hi := injOn_fst_Icc_of_isSideArc h hne
    have hi' := injOn_fst_Icc_of_isSideArc h' (e0 ▸ e1 ▸ hne)
    obtain ⟨-, hparam, -⟩ := h
    obtain ⟨-, hparam', -⟩ := h'
    have hcl := Skein.DiscArc.class_eq hparam hparam' hv hv' hi hi' e0 e1
      (fun hcc => absurd hcc hc) () ()
    rw [StatedTangle.ext_of_fst_eq (T' := arcTangle hparam () ()) hA,
      StatedTangle.ext_of_fst_eq (T' := arcTangle hparam' () ()) hA']
    unfold mk
    rw [hcl]
  rcases hends with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · exact key h' e0 e1 hA'
  · -- the second arc run through backwards is an arc of the mirror image of its triangulation
    refine key (isSideArc_mirrored h') (by simpa using e0) (by simpa using e1) ?_
    obtain ⟨-, hparam', -⟩ := h'
    exact hA'.trans (congrArg (fun B : StatedTangle (𝓡∂ 2)
      ((U : Set (Manifold.ClosedBall 2))ᶜ) Unit => B.1.1) (arcTangle_reverse hparam' () ())).symm

/-- **An edge of the disc with three marked points has only one class**: the class of the
vertical band over its chord.  Whatever the arc that is pushed into the triangle along the
side, its tangle is isotopic to the band over the chord. -/
theorem isEdgeClass_disc_iff {R : Type*} [CommRing R] (v : Rˣ) (k : Fin 3)
    (x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedDisc.triangulation k x ↔
      x = mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedDisc.arcTangleOpens k) := by
  refine ⟨?_, fun h => h ▸ isEdgeClass_arc v k⟩
  rintro ⟨-, ⟨⟩, k', A, a, n, hside, harc, hA, rfl, hn⟩
  obtain rfl : k' = k := hside
  obtain rfl : n = 0 := (isSimultaneousExponent_iff_of_not_transGen
    (MarkedDisc.not_transGen_cornerGlued _ _) (MarkedDisc.not_transGen_cornerGlued _ _)).1 hn
  rw [zpow_zero, Units.val_one, one_smul]
  have hg : ∀ y : Surface.idealTriangle,
      (Surface.MarkedDisc.triangulation.faceMap () y : Manifold.ClosedBall 2) =
        Surface.MarkedDisc.toDisc (Surface.toSimplex y) := fun y => by
    rw [Surface.MarkedDisc.triangulation_faceMap, Surface.MarkedDisc.toOpens_coe]
  have e := fst_end_of_isSideArc harc Surface.MarkedDisc.continuous_toDisc hg
  have e' := fst_end_of_isSideArc (isSideArc_arc k') Surface.MarkedDisc.continuous_toDisc hg
  exact mk_eq_mk_of_isSideArc_closedBall _ _ finite_compl_disc harc (isSideArc_arc k')
    (fst_ne_of_isSideArc_disc harc) (Or.inl ⟨e.1.trans e'.1.symm, e.2.trans e'.2.symm⟩) hA rfl

open Surface.IdealTriangulation in
/-- The two ends of a side of a triangle of the cut square are different corners, and two sides
with the same label have the same two ends, in the same or in the opposite order. -/
theorem squareMap_vertex_of_squareSide {f f' : Fin 2} {k k' : Fin 3}
    (h : squareSide f k = squareSide f' k') :
    squareMap f (stdSimplex.vertex k) ≠ squareMap f (stdSimplex.vertex (k + 1)) ∧
      (squareMap f (stdSimplex.vertex k) = squareMap f' (stdSimplex.vertex k') ∧
          squareMap f (stdSimplex.vertex (k + 1)) = squareMap f' (stdSimplex.vertex (k' + 1)) ∨
        squareMap f (stdSimplex.vertex k) = squareMap f' (stdSimplex.vertex (k' + 1)) ∧
          squareMap f (stdSimplex.vertex (k + 1)) = squareMap f' (stdSimplex.vertex k')) := by
  simp only [ne_eq, squareMap_eq_iff_real]
  fin_cases f <;> fin_cases f' <;> fin_cases k <;> fin_cases k' <;>
    simp [squareSide, squareMap] at h ⊢

/-- The disc with four marked points has finitely many marked points. -/
theorem finite_compl_square :
    ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ).Finite := by
  rw [Surface.MarkedSquare.compl_opens]
  refine Set.Finite.of_finite_image ((Set.toFinite {!₂[(0 : ℝ), -1], !₂[1, 0], !₂[0, 1],
    !₂[-1, 0]}).subset ?_) fun x _ y _ h => Manifold.ClosedBall.ext h
  rintro _ ⟨y, hy, rfl⟩
  rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    right
    left
    ext i
    fin_cases i <;> simp [h0, h1]
  · right
    right
    right
    ext i
    fin_cases i <;> simp [h0, h1]

open Surface.IdealTriangulation in
/-- Arcs along two sides with one label of a triangulation of the disc with four marked points
whose faces are the two triangles of the square, turned by a homeomorphism `ρ` of the square,
have the same class. -/
theorem mk_eq_mk_of_isSideArc_squareMap {R : Type*} [CommRing R] (q : Rˣ)
    {T : Surface.IdealTriangulation Surface.MarkedSquare.opens (Fin 2) (Fin 5)}
    (ρ : unitInterval × unitInterval ≃ₜ unitInterval × unitInterval)
    (hT : ∀ (f : Fin 2) (y : Surface.idealTriangle), (T.faceMap f y : Manifold.ClosedBall 2) =
      Surface.MarkedSquare.toDisc (ρ (squareMap f (Surface.toSimplex y))))
    {f f' : Fin 2} {k k' : Fin 3} {a a' : ℝ × ℝ → Manifold.ClosedBall 2 × ℝ}
    (h : IsSideArc T f k a) (h' : IsSideArc T f' k' a')
    (hside : squareSide f k = squareSide f' k')
    {A A' : MarkedTangle (𝓡∂ 2) ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hA' : A'.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a')) :
    mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R q A =
      mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R q A' := by
  have hc : ∀ f : Fin 2, Continuous fun y : stdSimplex ℝ (Fin 3) =>
      Surface.MarkedSquare.toDisc (ρ (squareMap f y)) := fun f =>
    Surface.MarkedSquare.continuous_toDisc.comp (ρ.continuous.comp (continuous_squareMap f))
  have hinj : Function.Injective fun p : unitInterval × unitInterval =>
      Surface.MarkedSquare.toDisc (ρ p) :=
    Surface.MarkedSquare.squareHomeomorph.injective.comp ρ.injective
  obtain ⟨e0, e1⟩ := fst_end_of_isSideArc h (hc f) (hT f)
  obtain ⟨e0', e1'⟩ := fst_end_of_isSideArc h' (hc f') (hT f')
  obtain ⟨hne, hends⟩ := squareMap_vertex_of_squareSide hside
  refine mk_eq_mk_of_isSideArc_closedBall _ q finite_compl_square h h' ?_ ?_ hA hA'
  · rw [e0, e1]
    exact fun heq => hne (hinj heq)
  · rw [e0, e1, e0', e1']
    rcases hends with ⟨c0, c1⟩ | ⟨c0, c1⟩
    · exact Or.inl ⟨by rw [c0], by rw [c1]⟩
    · exact Or.inr ⟨by rw [c0], by rw [c1]⟩

/-- **An edge of the disc with four marked points, cut by a diameter, has only one class**: the
class of the band over its chord, or over the curve next to the diameter.  For the diameter the
arc may be taken in either of the two triangles. -/
theorem isEdgeClass_square_iff {R : Type*} [CommRing R] (v : Rˣ) (e : Fin 5)
    (x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.triangulation e x ↔
      x = mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedSquare.arcTangleOpens e) := by
  refine ⟨?_, fun h => h ▸ isEdgeClass_square v e⟩
  rintro ⟨-, f, k, A, a, n, hside, harc, hA, rfl, hn⟩
  obtain rfl : n = 0 := (isSimultaneousExponent_iff_of_not_transGen
    (MarkedSquare.not_transGen_cornerGlued _ _).1
    (MarkedSquare.not_transGen_cornerGlued _ _).2).1 hn
  rw [zpow_zero, Units.val_one, one_smul]
  exact mk_eq_mk_of_isSideArc_squareMap _ (Homeomorph.refl _) (fun _ _ => rfl) harc
    (isSideArc_square e) (hside.trans (MarkedSquare.side_edgeFace e).symm) hA rfl

/-- **An edge of the disc with four marked points, cut by the other diameter, has only one
class**: the class of the band over its chord, or over the curve next to the new diameter. -/
theorem isEdgeClass_squareFlip_iff {R : Type*} [CommRing R] (v : Rˣ) (e : Fin 5)
    (x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.flipTriangulation e
        x ↔
      x = mk (Manifold.ClosedBall.orientation 2)
        ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedSquare.flipArcTangleOpens e) := by
  refine ⟨?_, fun h => h ▸ isEdgeClass_squareFlip v e⟩
  rintro ⟨-, f, k, A, a, n, hside, harc, hA, rfl, hn⟩
  obtain rfl : n = 0 := (isSimultaneousExponent_iff_of_not_transGen
    (MarkedSquare.not_transGen_cornerGlued_flip _ _).1
    (MarkedSquare.not_transGen_cornerGlued_flip _ _).2).1 hn
  rw [zpow_zero, Units.val_one, one_smul]
  refine mk_eq_mk_of_isSideArc_squareMap _ Surface.IdealTriangulation.squareTurn
    (fun _ _ => rfl) harc (isSideArc_squareFlip e) ?_ hA rfl
  exact Surface.IdealTriangulation.squareFlipLabel.injective
    (hside.trans (MarkedSquare.side_flipEdgeFace e).symm)

/-- A boundary edge of the disc with four marked points has the same classes for both
diameters. -/
theorem isEdgeClass_square_iff_squareFlip {R : Type*} [CommRing R] (v : Rˣ) {e : Fin 5}
    (he : e ≠ 0)
    (x : MullerSkein (Manifold.ClosedBall.orientation 2)
      ((Surface.MarkedSquare.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)) :
    IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.triangulation e x ↔
      IsEdgeClass (Manifold.ClosedBall.orientation 2) v Surface.MarkedSquare.flipTriangulation e
        x := by
  rw [isEdgeClass_square_iff, isEdgeClass_squareFlip_iff,
    MarkedSquare.flipArcTangleOpens_of_ne_zero he]

/-! ### A loop: the folded disc -/

/-- The folded triangulation of the disc with a marked point on its boundary circle and one at
its centre is smooth and positively oriented for the standard orientation of the disc. -/
theorem isSmooth_foldedDisc :
    Surface.FoldedDisc.triangulation.IsSmooth (𝓡∂ 2)
      ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.opens) :=
  ⟨finrank_euclideanSpace_fin, fun _ => ⟨Surface.FoldedDisc.planeFace,
    fun _ hp => Surface.FoldedDisc.planeFace_of_mem hp, Surface.FoldedDisc.contMDiffOn_planeFace,
    fun _ hp => Surface.FoldedDisc.exists_basis_mfderivWithin_planeFace hp⟩⟩

/-- The vertical band over the loop around the centre of the folded disc is an arc of the marked
disc along the side `0` of its triangle, the boundary circle: both of its ends are at the marked
point of the circle. -/
theorem isSideArc_loop (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    IsSideArc Surface.FoldedDisc.triangulation () 0
      (verticalBand MarkedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1) :=
  ⟨MarkedLoop.lift, MarkedLoop.isTangleParam_loop h₀ h₁ hh,
    fun _ ht => ⟨MarkedLoop.lift_pos ht, fun s _ => MarkedLoop.verticalBand_loop_fst _ _ ht s⟩,
    MarkedLoop.injOn_lift, MarkedLoop.tendsto_lift_zero, MarkedLoop.tendsto_lift_one⟩

/-- The closed disc with a marked point on its boundary circle and a marked point at its centre
is cut into one folded triangle, whose side `0` is the boundary circle: an edge with both ends at
the marked point of the circle.  Pushed into the disc it is a loop around the centre, which runs
counterclockwise, so that its start is clockwise to its end.  When the loop rises from its start
to its end, the clockwise end is the lower, and the exponent of its ends is `1`. -/
theorem isEndExponent_loop_of_lt {h₀ h₁ : ℝ} (hlt : h₀ < h₁) :
    IsEndExponent Surface.FoldedDisc.triangulation.side () 0 h₀ h₁ 1 :=
  ⟨fun _ => ⟨fun h => absurd hlt (not_lt.2 h.le), fun _ => rfl⟩,
    fun h => absurd h MarkedLoop.not_transGen_cornerGlued,
    fun h => absurd MarkedLoop.transGen_cornerGlued h⟩

/-- When the loop of the folded disc falls from its start to its end, the clockwise end is the
higher, and the exponent of its ends is `-1`. -/
theorem isEndExponent_loop_of_gt {h₀ h₁ : ℝ} (hgt : h₁ < h₀) :
    IsEndExponent Surface.FoldedDisc.triangulation.side () 0 h₀ h₁ (-1) :=
  ⟨fun _ => ⟨fun _ => rfl, fun h => absurd hgt (not_lt.2 h.le)⟩,
    fun h => absurd h MarkedLoop.not_transGen_cornerGlued,
    fun h => absurd MarkedLoop.transGen_cornerGlued h⟩

/-- The centre of the folded disc is a marked point in the interior of the disc, so this disc is
not a marked surface, and none of its two edges has a class in its skein algebra, for either
orientation: the loop around the centre is an arc along the boundary circle, with an exponent of
its ends, in a smooth and positively oriented triangle, and still `v` times its class is not a
class of the circle. -/
theorem not_isEdgeClass_foldedDisc {R : Type*} [CommRing R] (v : Rˣ)
    (o : Manifold.Orientation (𝓡∂ 2) (Manifold.ClosedBall 2)) (e : Fin 2)
    (x : MullerSkein o ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)) :
    ¬ IsEdgeClass o v Surface.FoldedDisc.triangulation e x := by
  have hv : ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 := by simp
  refine not_isEdgeClass_of_mem_interior (p := Manifold.ClosedBall.mk 0 hv) (fun h => ?_) ?_
  · exact h (Or.inl ⟨rfl, rfl⟩)
  · rw [Manifold.ClosedBall.interior_eq]
    change ‖(0 : EuclideanSpace ℝ (Fin 2))‖ < 1
    simp

/-- The two ends of an arc of the folded disc lie over the marked point of the boundary circle,
since no end of a band lies over the centre, which is an interior point; so the two ends are at
different heights. -/
theorem height_ne_of_isSideArc_folded {k : Fin 3} {a : ℝ × ℝ → Manifold.ClosedBall 2 × ℝ}
    (h : IsSideArc Surface.FoldedDisc.triangulation () k a) : (a (0, 0)).2 ≠ (a (1, 0)).2 := by
  obtain ⟨c, ⟨⟨-, -, -, hinj, hbd, -⟩, hends, -, hheight⟩, -⟩ := h
  have hrect0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have hrect1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  -- both ends lie over the marked point of the circle
  have hpt : ∀ t ∈ ({0, 1} : Set ℝ), (t, (0 : ℝ)) ∈ bandRect →
      ((a (t, 0)).1.val 0 = -1 ∧ (a (t, 0)).1.val 1 = 0) ∧
        a (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (Manifold.ClosedBall 2 × ℝ) := by
    intro t ht hrect
    have hb : a (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (Manifold.ClosedBall 2 × ℝ) :=
      (hbd 0 (t, 0) hrect).2 (by rcases ht with rfl | rfl <;> simp)
    have hb' := hb
    rw [ModelWithCorners.boundary_of_boundaryless_right] at hb'
    have hb1 : (a (t, 0)).1 ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := hb'.1
    rw [Manifold.ClosedBall.boundary_eq] at hb1
    have hm := (hends 0 t ht 0 (by norm_num)).1
    rw [Surface.FoldedDisc.compl_opens] at hm
    rcases hm with ⟨h0, h1⟩ | hm
    · exfalso
      have hn : ‖(a (t, 0)).1.val‖ ^ 2 = 0 := by
        rw [Surface.MarkedDisc.norm_sq_eq, h0, h1]
        ring
      have hb2 : ‖(a (t, 0)).1.val‖ = 1 := hb1
      rw [hb2] at hn
      norm_num at hn
    · exact ⟨hm, hb⟩
  obtain ⟨hP, hPb⟩ := hpt 0 (by simp) hrect0
  obtain ⟨hQ, hQb⟩ := hpt 1 (by simp) hrect1
  have hPQ : (a (0, 0)).1 = (a (1, 0)).1 :=
    Surface.MarkedDisc.disc_ext (hP.1.trans hQ.1.symm) (hP.2.trans hQ.2.symm)
  intro heq
  have hmem : ∀ p ∈ bandRect, a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => a) := fun p hp =>
    Or.inr (Set.mem_iUnion.2 ⟨0, p, hp, rfl⟩)
  have h1 := hheight _ (hmem _ hrect0) _ (hmem _ hrect1) hPb hQb (by rw [hPQ]) heq
  exact zero_ne_one (congrArg Prod.fst (hinj 0 0 _ hrect0 _ hrect1 h1).2)

/-- On the folded disc the element that a vertical band over the loop around the centre gives
for the boundary circle, the power of `v` of its exponent times its class, does not depend on
the height function or on the width of the band, but only on whether the loop rises or falls
from its start to its end.  If it rises, the element is `v` times the class of the loop from
the height `0` to the height `3`; if it falls, it is `v⁻¹` times the class of the loop from the
height `3` to the height `0`. -/
theorem smul_mk_eq_smul_mk_loopTangle {R : Type*} [CommRing R] (v : Rˣ) {η : ℝ → ℝ} {r : ℝ}
    {A : MarkedTangle (𝓡∂ 2) ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ)}
    {n : ℤ}
    (ha : IsSideArc Surface.FoldedDisc.triangulation () 0 (verticalBand MarkedLoop.loop η r))
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand MarkedLoop.loop η r))
    (hn : IsEndExponent Surface.FoldedDisc.triangulation.side () 0 (η 0) (η 1) n) :
    (η 0 < η 1 → ((v ^ n : Rˣ) : R) • mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A =
      (v : R) • mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedLoop.loopTangle 0 3 (by norm_num))) ∧
    (η 1 < η 0 → ((v ^ n : Rˣ) : R) • mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A =
      ((v⁻¹ : Rˣ) : R) • mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedLoop.loopTangle 3 0 (by norm_num))) := by
  obtain ⟨-, hparam, -⟩ := ha
  have hAeq : A = arcTangle hparam () () := StatedTangle.ext_of_fst_eq hA
  have hchain := hn.1 MarkedLoop.transGen_cornerGlued
  have hcls : ∀ (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|), 0 < (η 0 - η 1) * (h₀ - h₁) →
      mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A =
      mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2)
        (MarkedLoop.loopTangle h₀ h₁ hh) := by
    intro h₀ h₁ hh hsign
    rw [hAeq]
    unfold mk
    rw [class_arcTangle_verticalBand_eq_of_order hparam (MarkedLoop.isTangleParam_loop h₀ h₁ hh)
      (fun t ht t' ht' hne e => ?_) (fun _ => ?_) () ()]
    · rfl
    · rcases MarkedLoop.eq_of_loop_eq ht ht' e with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hne
      · nlinarith [hsign]
      · nlinarith [hsign]
    · nlinarith [hsign]
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · rw [hchain.2 hlt, zpow_one, hcls 0 3 (by norm_num) (by nlinarith)]
  · rw [hchain.1 hgt, zpow_neg_one, hcls 3 0 (by norm_num) (by nlinarith)]

/-- The centre of the folded disc is a marked point in the interior of the surface, where no
tangle ends, and the skein module does not see it: the loop around the centre bounds a disc, the
cone from the marked point of the circle, so it is a trivial arc and its class is `0`, the value
of a contractible arc.  Hence the element that a vertical band over the loop gives for the
boundary circle is `0` whatever the order of the heights of its two ends: on this disc the
rising and the falling loop give the same element. -/
theorem smul_mk_eq_zero_of_isSideArc_loop {R : Type*} [CommRing R] (v : Rˣ) {η : ℝ → ℝ} {r : ℝ}
    {A : MarkedTangle (𝓡∂ 2) ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ)}
    {n : ℤ}
    (ha : IsSideArc Surface.FoldedDisc.triangulation () 0 (verticalBand MarkedLoop.loop η r))
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand MarkedLoop.loop η r))
    (hn : IsEndExponent Surface.FoldedDisc.triangulation.side () 0 (η 0) (η 1) n) :
    ((v ^ n : Rˣ) : R) • mk (Manifold.ClosedBall.orientation 2)
        ((Surface.FoldedDisc.opens : Set (Manifold.ClosedBall 2))ᶜ) R (v ^ 2) A = 0 := by
  have hne : η 0 ≠ η 1 := by
    have h := height_ne_of_isSideArc_folded ha
    simpa [verticalBand] using h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [(smul_mk_eq_smul_mk_loopTangle v ha hA hn).1 hlt, MarkedLoop.mk_loopTangle, smul_zero]
  · rw [(smul_mk_eq_smul_mk_loopTangle v ha hA hn).2 hgt, MarkedLoop.mk_loopTangle, smul_zero]

/-- The mirror image of the folded triangle has the same sides on the same edges. -/
theorem side_foldedDisc_mirrored :
    Surface.FoldedDisc.triangulation.mirrored.side = Surface.FoldedDisc.triangulation.side := by
  funext f k
  fin_cases k <;> rfl

/-- In the mirror image of the folded triangle, which exchanges the vertices `0` and `1`, the
loop around the centre run through backwards is an arc along the side `0`, the boundary
circle. -/
theorem isSideArc_loop_mirrored (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    IsSideArc Surface.FoldedDisc.triangulation.mirrored () 0
      (fun p : ℝ × ℝ =>
        verticalBand MarkedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (1 - p.1, p.2)) :=
  isSideArc_mirrored (isSideArc_loop h₀ h₁ hh)

/-! ### A loop around a puncture: the punctured disc -/

/-- The folded triangulation of the disc without its centre, with a marked point on its boundary
circle, is smooth and positively oriented for the standard orientation of the disc. -/
theorem isSmooth_puncturedDisc :
    Surface.FoldedDisc.puncturedTriangulation.IsSmooth (𝓡∂ 2)
      (((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured).restrictOpens Surface.FoldedDisc.puncturedOpens) :=
  ⟨finrank_euclideanSpace_fin, fun _ => ⟨Surface.FoldedDisc.puncturedPlaneFace,
    fun _ hp => Surface.FoldedDisc.puncturedPlaneFace_of_mem hp,
    Surface.FoldedDisc.contMDiffOn_puncturedPlaneFace,
    fun _ hp => Surface.FoldedDisc.exists_basis_mfderivWithin_puncturedPlaneFace hp⟩⟩

/-- The vertical band over the loop around the puncture of the punctured disc is an arc along the
side `0` of its folded triangle, the boundary circle: both of its ends are at the marked point. -/
theorem isSideArc_puncturedLoop (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) :
    IsSideArc Surface.FoldedDisc.puncturedTriangulation () 0
      (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1) :=
  ⟨MarkedLoop.lift, PuncturedLoop.isTangleParam_loop h₀ h₁ hh,
    fun _ ht => ⟨MarkedLoop.lift_pos ht,
      fun s _ => Subtype.ext (PuncturedLoop.verticalBand_loop_fst _ _ ht s)⟩,
    MarkedLoop.injOn_lift, MarkedLoop.tendsto_lift_zero, MarkedLoop.tendsto_lift_one⟩

/-- The marked point of the punctured disc lies on its boundary circle. -/
theorem compl_punctured_subset_boundary :
    ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) ⊆
      (𝓡∂ 2).boundary Surface.FoldedDisc.punctured := by
  intro y hy
  have hy' : y.1.val 0 = -1 ∧ y.1.val 1 = 0 :=
    not_not.1 fun hne => hy ((Surface.FoldedDisc.mem_puncturedOpens_iff _).2 hne)
  have hb : (y : Manifold.ClosedBall 2) ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
    rw [Manifold.ClosedBall.boundary_eq]
    have hn : ‖y.1.val‖ ^ 2 = 1 := by
      rw [Surface.MarkedDisc.norm_sq_eq, hy'.1, hy'.2]
      norm_num
    have h0 := norm_nonneg y.1.val
    change ‖y.1.val‖ = 1
    nlinarith
  change (𝓡∂ 2).IsBoundaryPoint y
  change (𝓡∂ 2).IsBoundaryPoint (y : Manifold.ClosedBall 2) at hb
  rw [ModelWithCorners.isBoundaryPoint_iff] at hb ⊢
  exact hb

/-- The closed disc without its centre, with a marked point on its boundary circle, is cut into
one folded triangle whose side `0` is the boundary circle, an edge with both ends at the marked
point; the centre is a puncture.  Pushed into the disc the edge is a loop around the puncture,
which runs counterclockwise, so that its start is clockwise to its end.  When the loop rises from
its start to its end, the clockwise end is the lower, and the class of the edge is `v` times the
class of the loop: Muller's class of the loop with simultaneous ends. -/
theorem isEdgeClass_puncturedLoop_of_lt {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) :
    IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
      v Surface.FoldedDisc.puncturedTriangulation 0
      ((v : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  have e0 : (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (0, 0)).2 = h₀ := by
    simp
  have e1 : (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (1, 0)).2 = h₁ := by
    simp
  refine ⟨compl_punctured_subset_boundary, (), 0, PuncturedLoop.loopTangle h₀ h₁ hh,
    verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1, 1, rfl,
    isSideArc_puncturedLoop h₀ h₁ hh, rfl, by rw [zpow_one], ?_⟩
  rw [e0, e1]
  exact (isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc hlt.ne).2
    (isEndExponent_loop_of_lt hlt)

/-- When the loop around the puncture falls from its start to its end, the clockwise end is the
higher, and the class of the boundary circle is `v⁻¹` times the class of the loop. -/
theorem isEdgeClass_puncturedLoop_of_gt {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hgt : h₁ < h₀) :
    IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
      v Surface.FoldedDisc.puncturedTriangulation 0
      (((v⁻¹ : Rˣ) : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  have e0 : (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (0, 0)).2 = h₀ := by
    simp
  have e1 : (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (1, 0)).2 = h₁ := by
    simp
  refine ⟨compl_punctured_subset_boundary, (), 0, PuncturedLoop.loopTangle h₀ h₁ hh,
    verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1, -1, rfl,
    isSideArc_puncturedLoop h₀ h₁ hh, rfl, by rw [zpow_neg_one], ?_⟩
  rw [e0, e1]
  exact (isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc hgt.ne').2
    (isEndExponent_loop_of_gt hgt)

/-- The two ends of an arc of the punctured disc lie over its one marked point, so they are at
different heights. -/
theorem height_ne_of_isSideArc_punctured {k : Fin 3}
    {a : ℝ × ℝ → Surface.FoldedDisc.punctured × ℝ}
    (h : IsSideArc Surface.FoldedDisc.puncturedTriangulation () k a) :
    (a (0, 0)).2 ≠ (a (1, 0)).2 := by
  obtain ⟨c, ⟨⟨-, -, -, hinj, hbd, -⟩, hends, -, hheight⟩, -⟩ := h
  have hrect0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
  have hrect1 : ((1 : ℝ), (0 : ℝ)) ∈ bandRect := ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩⟩
  -- both ends lie over the marked point of the circle
  have hpt : ∀ t ∈ ({0, 1} : Set ℝ), (t, (0 : ℝ)) ∈ bandRect →
      ((a (t, 0)).1.1.val 0 = -1 ∧ (a (t, 0)).1.1.val 1 = 0) ∧
        a (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (Surface.FoldedDisc.punctured × ℝ) := by
    intro t ht hrect
    have hb : a (t, 0) ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (Surface.FoldedDisc.punctured × ℝ) :=
      (hbd 0 (t, 0) hrect).2 (by rcases ht with rfl | rfl <;> simp)
    have hm := (hends 0 t ht 0 (by norm_num)).1
    exact ⟨not_not.1 fun hne => hm ((Surface.FoldedDisc.mem_puncturedOpens_iff _).2 hne), hb⟩
  obtain ⟨hP, hPb⟩ := hpt 0 (by simp) hrect0
  obtain ⟨hQ, hQb⟩ := hpt 1 (by simp) hrect1
  have hPQ : (a (0, 0)).1 = (a (1, 0)).1 :=
    Subtype.ext (Surface.MarkedDisc.disc_ext (hP.1.trans hQ.1.symm) (hP.2.trans hQ.2.symm))
  intro heq
  have hmem : ∀ p ∈ bandRect, a p ∈ bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => a) := fun p hp =>
    Or.inr (Set.mem_iUnion.2 ⟨0, p, hp, rfl⟩)
  have h1 := hheight _ (hmem _ hrect0) _ (hmem _ hrect1) hPb hQb (by rw [hPQ]) heq
  exact zero_ne_one (congrArg Prod.fst (hinj 0 0 _ hrect0 _ hrect1 h1).2)

/-- Every class of the boundary circle of the punctured disc carries a power of `v`: it is `v` or
`v⁻¹` times the class of a tangle.  The two ends of an arc along the circle lie at the marked
point, at different heights. -/
theorem exists_eq_smul_mk_of_isEdgeClass_puncturedLoop {R : Type*} [CommRing R] (v : Rˣ)
    (x : MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2))
    (h : IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x) :
    ∃ A : MarkedTangle (𝓡∂ 2)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ),
      x = (v : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
            Surface.FoldedDisc.punctured)
          ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2) A ∨
        x = ((v⁻¹ : Rˣ) : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
            Surface.FoldedDisc.punctured)
          ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
          A := by
  obtain ⟨-, ⟨⟩, k, A, a, n, hside, harc, -, hx, hexp⟩ := h
  have aux : ∀ k : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) k = 0 → k = 0 := by decide
  obtain rfl : k = 0 := aux k hside
  have hchain := ((isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc
    (height_ne_of_isSideArc_punctured harc)).1 hexp).1 MarkedLoop.transGen_cornerGlued
  rcases lt_or_gt_of_ne (height_ne_of_isSideArc_punctured harc) with hlt | hgt
  · exact ⟨A, Or.inl (by rw [hx, hchain.2 hlt, zpow_one])⟩
  · exact ⟨A, Or.inr (by rw [hx, hchain.1 hgt, zpow_neg_one])⟩

/-- For the reversed orientation of the punctured disc the folded triangle is negatively
oriented, and its boundary circle still has a class: the start of the loop is then
counterclockwise to its end, so for the rising loop the class is `v⁻¹` times the class of the
loop, where it is `v` times it on the disc itself. -/
theorem isEdgeClass_puncturedLoop_neg_of_lt {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) :
    IsEdgeClass (-(Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
      v Surface.FoldedDisc.puncturedTriangulation 0
      (((v⁻¹ : Rˣ) : R) • mk (-(Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  refine ⟨compl_punctured_subset_boundary, (), 0, PuncturedLoop.loopTangle h₀ h₁ hh,
    verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1, -1, rfl,
    isSideArc_puncturedLoop h₀ h₁ hh, rfl, by rw [zpow_neg_one], ?_⟩
  rw [isSimultaneousExponent_neg]
  refine (isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc ?_).2 ?_
  · simpa using hlt.ne
  · simp
    exact isEndExponent_loop_of_lt hlt

/-- For the reversed orientation of the punctured disc the falling loop has the power `v`. -/
theorem isEdgeClass_puncturedLoop_neg_of_gt {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hgt : h₁ < h₀) :
    IsEdgeClass (-(Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
      v Surface.FoldedDisc.puncturedTriangulation 0
      ((v : R) • mk (-(Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  refine ⟨compl_punctured_subset_boundary, (), 0, PuncturedLoop.loopTangle h₀ h₁ hh,
    verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1, 1, rfl,
    isSideArc_puncturedLoop h₀ h₁ hh, rfl, by rw [zpow_one], ?_⟩
  rw [isSimultaneousExponent_neg]
  refine (isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc ?_).2 ?_
  · simpa using hgt.ne'
  · simp
    exact isEndExponent_loop_of_gt hgt

/-- **An arc along the boundary circle of the punctured disc turns once around the puncture.**
Read the punctured disc in the complex plane.  Along the middle line of every arc that runs
inside the folded triangle from the vertex `0` to the vertex `1`, from the marked point to
itself, the point of the disc has a continuous logarithm which changes by `2 π i`: the arc
leaves the marked point below the glued radius and comes back above it. -/
theorem exists_log_of_isSideArc_punctured {a : ℝ × ℝ → Surface.FoldedDisc.punctured × ℝ}
    (h : IsSideArc Surface.FoldedDisc.puncturedTriangulation () 0 a) :
    ∃ l : ℝ → ℂ, ContinuousOn l (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Complex.exp (l t) = Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1) ∧
      l 1 - l 0 = 2 * Real.pi * Complex.I := by
  obtain ⟨c, hparam, hface, -, h0, h1⟩ := h
  have hz : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hcont : ContinuousOn
      (fun t : ℝ => Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1) (Set.Icc 0 1) := by
    refine Surface.FoldedDisc.continuous_puncturedToComplex.comp_continuousOn
      (continuous_fst.comp_continuousOn ?_)
    exact (hparam.1.2.1 0).continuousOn.comp (f := fun t : ℝ => (t, (0 : ℝ))) (by fun_prop)
      fun t ht => ⟨ht, hz⟩
  have hmid : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1 =
        Surface.FoldedDisc.puncturedToComplex
          (Surface.FoldedDisc.puncturedTriangulation.faceMap () (c t) :
            Surface.FoldedDisc.puncturedOpens) :=
    fun t ht => congrArg _ ((hface t ht).2 0 hz)
  have hend : ∀ t ∈ ({0, 1} : Set ℝ),
      Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1 = -1 := fun t ht =>
    Surface.FoldedDisc.puncturedToComplex_of_not_mem (hparam.2.1 0 t ht 0 hz).1
  have hpos0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, 0 < (c t : Fin 3 → ℝ) i := by
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using (hface t ht).1
  have hpos1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), ∀ i, 0 < (c t : Fin 3 → ℝ) i := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using (hface t ht).1
  have hf : ContinuousOn
      (fun t : ℝ => Complex.log (Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1))
      (Set.Ioo 0 1) :=
    (hcont.mono Set.Ioo_subset_Icc_self).clog fun t ht => by
      rw [hmid t ht]
      exact Surface.FoldedDisc.puncturedToComplex_faceMap_mem_slitPlane ((hface t ht).1 0)
        ((hface t ht).1 1)
  have ht0 : Filter.Tendsto
      (fun t : ℝ => Complex.log (Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1))
      (𝓝[>] 0) (𝓝 (-(Real.pi * Complex.I))) :=
    (Surface.FoldedDisc.tendsto_log_puncturedToComplex_faceMap_zero hpos0 h0).congr' (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      rw [hmid t ht])
  have ht1 : Filter.Tendsto
      (fun t : ℝ => Complex.log (Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1))
      (𝓝[<] 1) (𝓝 (Real.pi * Complex.I)) :=
    (Surface.FoldedDisc.tendsto_log_puncturedToComplex_faceMap_one hpos1 h1).congr' (by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht
      rw [hmid t ht])
  refine ⟨extendFrom (Set.Ioo 0 1)
      (fun t : ℝ => Complex.log (Surface.FoldedDisc.puncturedToComplex (a (t, 0)).1)),
    continuousOn_Icc_extendFrom_Ioo hf ht0 ht1, fun t ht => ?_, ?_⟩
  · rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · rw [eq_lim_at_left_extendFrom_Ioo zero_lt_one ht0, hend 0 (by simp), Complex.exp_neg,
        Complex.exp_pi_mul_I]
      norm_num
    · rcases eq_or_lt_of_le ht.2 with rfl | hlt'
      · rw [eq_lim_at_right_extendFrom_Ioo zero_lt_one ht1, hend 1 (by simp),
          Complex.exp_pi_mul_I]
      · rw [extendFrom_extends hf t ⟨hlt, hlt'⟩,
          Complex.exp_log (Surface.FoldedDisc.puncturedToComplex_ne_zero _)]
  · rw [eq_lim_at_left_extendFrom_Ioo zero_lt_one ht0,
      eq_lim_at_right_extendFrom_Ioo zero_lt_one ht1]
    ring

/-- **The arc of every class of the boundary circle turns once around the puncture.**  For every
arc inside the folded triangle of the punctured disc along its side `0`, the number of turns of
the arc around the puncture, counted from its lower to its higher end, is `1` when the arc rises
from its start to its end and `-1` when it falls. -/
theorem isArcTurns_of_isSideArc_punctured {a : ℝ × ℝ → Surface.FoldedDisc.punctured × ℝ}
    {A : MarkedTangle (𝓡∂ 2)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ)}
    (h : IsSideArc Surface.FoldedDisc.puncturedTriangulation () 0 a)
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a)) :
    ((a (0, 0)).2 < (a (1, 0)).2 →
        StatedTangle.IsArcTurns Surface.FoldedDisc.puncturedToComplex A
          Surface.FoldedDisc.puncturedMark 1) ∧
      ((a (1, 0)).2 < (a (0, 0)).2 →
        StatedTangle.IsArcTurns Surface.FoldedDisc.puncturedToComplex A
          Surface.FoldedDisc.puncturedMark (-1)) := by
  obtain ⟨l, hl, hexp, hk⟩ := exists_log_of_isSideArc_punctured h
  obtain ⟨c, hparam, -⟩ := h
  have hz : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hx : ∀ t ∈ ({0, 1} : Set ℝ), (a (t, 0)).1 = Surface.FoldedDisc.puncturedMark := by
    intro t ht
    have hm := (hparam.2.1 0 t ht 0 hz).1
    rw [Surface.FoldedDisc.compl_puncturedOpens] at hm
    exact hm
  exact StatedTangle.isArcTurns_of_param hparam hA (hx 0 (by simp)) (hx 1 (by simp))
    Surface.FoldedDisc.continuous_puncturedToComplex Surface.FoldedDisc.puncturedToComplex_ne_zero
    hl hexp (k := 1) (by rw [hk]; push_cast; ring)

/-! ### The turns functional on the punctured disc -/

/-- In a ring where the square of the unit `v` is `-1`, the inverse of `v` is `-v`. -/
theorem inv_eq_neg_of_sq_eq_neg_one {R : Type*} [CommRing R] {v : Rˣ}
    (hv : ((v ^ 2 : Rˣ) : R) = -1) : ((v⁻¹ : Rˣ) : R) = -v := by
  have h1 : (v : R) * v = -1 := by rw [← sq, ← Units.val_pow_eq_pow_val, hv]
  have h2 : (v : R) * ((v⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  linear_combination ((v⁻¹ : Rˣ) : R) * h1 - (v : R) * h2

/-- In a ring other than the zero ring where `3 = 0`, a unit `v` whose square is `-1` is
neither `1`, nor `-1`, nor its own inverse. -/
theorem ne_of_sq_eq_neg_one {R : Type*} [CommRing R] {v : Rˣ} [Nontrivial R]
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) :
    (1 : R) ≠ v ∧ (-1 : R) ≠ v ∧ ((v⁻¹ : Rˣ) : R) ≠ v := by
  have h1 : (v : R) * v = -1 := by rw [← sq, ← Units.val_pow_eq_pow_val, hv]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [← h] at h1
    exact one_ne_zero (α := R) (by linear_combination h3 - h1)
  · rw [← h] at h1
    exact one_ne_zero (α := R) (by linear_combination h3 - h1)
  · rw [inv_eq_neg_of_sq_eq_neg_one hv] at h
    exact v.ne_zero (by linear_combination (v : R) * h3 + h)

/-- The loop around the puncture makes one turn when it rises from its start to its end: the
turns functional takes the value `1` on its class. -/
theorem arcTurnsFunctional_mk_puncturedLoop_of_lt {R : Type*} [CommRing R] {v : Rˣ}
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|)
    (hlt : h₀ < h₁) :
    arcTurnsFunctional ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) Surface.FoldedDisc.connectedComponentIn_compl_puncturedOpens
      Surface.FoldedDisc.continuous_puncturedToComplex Surface.FoldedDisc.puncturedToComplex_ne_zero
      hv h3 (mk _ _ R (v ^ 2) (PuncturedLoop.loopTangle h₀ h₁ hh)) = 1 := by
  have hturn := (isArcTurns_of_isSideArc_punctured (isSideArc_puncturedLoop h₀ h₁ hh)
    (A := PuncturedLoop.loopTangle h₀ h₁ hh) rfl).1 (by simpa using hlt)
  rw [arcTurnsFunctional_mk, hturn.arcTurnsValue_eq R, Int.cast_one]

/-- The loop around the puncture makes one turn backwards, from its lower to its higher end,
when it falls from its start to its end: the turns functional takes the value `-1` on its
class. -/
theorem arcTurnsFunctional_mk_puncturedLoop_of_gt {R : Type*} [CommRing R] {v : Rˣ}
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|)
    (hgt : h₁ < h₀) :
    arcTurnsFunctional ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) Surface.FoldedDisc.connectedComponentIn_compl_puncturedOpens
      Surface.FoldedDisc.continuous_puncturedToComplex Surface.FoldedDisc.puncturedToComplex_ne_zero
      hv h3 (mk _ _ R (v ^ 2) (PuncturedLoop.loopTangle h₀ h₁ hh)) = -1 := by
  have hturn := (isArcTurns_of_isSideArc_punctured (isSideArc_puncturedLoop h₀ h₁ hh)
    (A := PuncturedLoop.loopTangle h₀ h₁ hh) rfl).2 (by simpa using hgt)
  rw [arcTurnsFunctional_mk, hturn.arcTurnsValue_eq R, Int.cast_neg, Int.cast_one]

/-- **Every class of the boundary circle of the punctured disc has the same turns value.**  Over
a ring where `3 = 0`, for a unit `v` whose square is `-1`, the turns functional takes the value
`v` on every class of the boundary circle: whatever arc is taken inside the folded triangle,
and whichever of its two ends is the higher, the power of `v` in the class makes up for the
direction in which the arc turns around the puncture. -/
theorem arcTurnsFunctional_of_isEdgeClass_puncturedLoop {R : Type*} [CommRing R] {v : Rˣ}
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0)
    (x : MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2))
    (h : IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x) :
    arcTurnsFunctional ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) Surface.FoldedDisc.connectedComponentIn_compl_puncturedOpens
      Surface.FoldedDisc.continuous_puncturedToComplex Surface.FoldedDisc.puncturedToComplex_ne_zero
      hv h3 x = v := by
  obtain ⟨-, ⟨⟩, k, A, a, n, hside, harc, hA, hx, hexp⟩ := h
  have aux : ∀ k : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) k = 0 → k = 0 := by decide
  obtain rfl : k = 0 := aux k hside
  have hchain := ((isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc
    (height_ne_of_isSideArc_punctured harc)).1 hexp).1 MarkedLoop.transGen_cornerGlued
  have hturn := isArcTurns_of_isSideArc_punctured harc hA
  rcases lt_or_gt_of_ne (height_ne_of_isSideArc_punctured harc) with hlt | hgt
  · rw [hx, hchain.2 hlt, zpow_one, map_smul, arcTurnsFunctional_mk,
      (hturn.1 hlt).arcTurnsValue_eq R]
    simp
  · rw [hx, hchain.1 hgt, zpow_neg_one, map_smul, arcTurnsFunctional_mk,
      (hturn.2 hgt).arcTurnsValue_eq R, inv_eq_neg_of_sq_eq_neg_one hv]
    simp

/-- The classes of the boundary circle of the punctured disc are not zero, over a ring other
than the zero ring where `3 = 0` and the square of `v` is `-1`: the edge with both ends at one
marked point has a class which the relations of the skein algebra do not kill. -/
theorem ne_zero_of_isEdgeClass_puncturedLoop {R : Type*} [CommRing R] {v : Rˣ} [Nontrivial R]
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0)
    (x : MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2))
    (h : IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x) :
    x ≠ 0 := by
  rintro rfl
  have h1 := arcTurnsFunctional_of_isEdgeClass_puncturedLoop hv h3 _ h
  rw [map_zero] at h1
  exact v.ne_zero h1.symm

/-- **The power of `v` cannot be dropped.**  Over a ring other than the zero ring where `3 = 0`
and the square of `v` is `-1`, the class of the loop around the puncture itself, without a power
of `v`, is not a class of the boundary circle, whichever of its ends is the higher. -/
theorem not_isEdgeClass_puncturedLoop_mk {R : Type*} [CommRing R] {v : Rˣ} [Nontrivial R]
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) :
    ¬ IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0
      (mk ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  intro h
  have h1 := arcTurnsFunctional_of_isEdgeClass_puncturedLoop hv h3 _ h
  have hne : h₀ ≠ h₁ := by
    rintro rfl
    simp at hh
    linarith
  obtain ⟨n1, n2, -⟩ := ne_of_sq_eq_neg_one hv h3
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [arcTurnsFunctional_mk_puncturedLoop_of_lt hv h3 hh hlt] at h1
    exact n1 h1
  · rw [arcTurnsFunctional_mk_puncturedLoop_of_gt hv h3 hh hgt] at h1
    exact n2 h1

/-- **The two powers of `v` cannot be exchanged.**  Over a ring other than the zero ring where
`3 = 0` and the square of `v` is `-1`, `v⁻¹` times the class of the rising loop around the
puncture is not a class of the boundary circle: the turns functional takes the value `v⁻¹` on
it, and `v` on every class of the circle. -/
theorem not_isEdgeClass_puncturedLoop_inv_smul_of_lt {R : Type*} [CommRing R] {v : Rˣ}
    [Nontrivial R]
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|)
    (hlt : h₀ < h₁) :
    ¬ IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0
      (((v⁻¹ : Rˣ) : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  intro h
  have h1 := arcTurnsFunctional_of_isEdgeClass_puncturedLoop hv h3 _ h
  rw [map_smul, arcTurnsFunctional_mk_puncturedLoop_of_lt hv h3 hh hlt, smul_eq_mul,
    mul_one] at h1
  exact (ne_of_sq_eq_neg_one hv h3).2.2 h1

/-- Likewise `v` times the class of the falling loop around the puncture is not a class of the
boundary circle. -/
theorem not_isEdgeClass_puncturedLoop_smul_of_gt {R : Type*} [CommRing R] {v : Rˣ}
    [Nontrivial R]
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|)
    (hgt : h₁ < h₀) :
    ¬ IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0
      ((v : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  intro h
  have h1 := arcTurnsFunctional_of_isEdgeClass_puncturedLoop hv h3 _ h
  rw [map_smul, arcTurnsFunctional_mk_puncturedLoop_of_gt hv h3 hh hgt, smul_eq_mul,
    mul_neg, mul_one, ← inv_eq_neg_of_sq_eq_neg_one hv] at h1
  exact (ne_of_sq_eq_neg_one hv h3).2.2 h1

/-- The hypotheses of the tests on the punctured disc are met: there is a ring, not the zero
ring, with `3 = 0` and a unit whose square is `-1`, and over it the boundary circle of the
punctured disc has a class, which is not zero. -/
theorem exists_isEdgeClass_puncturedLoop_ne_zero :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (v : Rˣ)
      (x : MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)),
      IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x ∧
        x ≠ 0 := by
  obtain ⟨R, instR, instN, v, h3, hv⟩ := exists_unit_sq_eq_neg_one_of_three_eq_zero
  have hh : (2 : ℝ) < |0 - 3| := by norm_num
  have h := isEdgeClass_puncturedLoop_of_lt (R := R) v hh (by norm_num)
  exact ⟨R, instR, instN, v, _, h, ne_zero_of_isEdgeClass_puncturedLoop hv h3 _ h⟩

/-- Over a ring where `3 = 0` and the square of `v` is `-1`, no other multiple of a class of the
boundary circle of the punctured disc is a class of it: if `x` and `c • x` are both classes of
the circle, then `c = 1`. -/
theorem eq_one_of_isEdgeClass_puncturedLoop_smul {R : Type*} [CommRing R] {v : Rˣ}
    (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0) (c : R)
    (x : MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2))
    (h : IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x)
    (hc : IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 (c • x)) :
    c = 1 := by
  have h1 := arcTurnsFunctional_of_isEdgeClass_puncturedLoop hv h3 _ h
  have h2 := arcTurnsFunctional_of_isEdgeClass_puncturedLoop hv h3 _ hc
  rw [map_smul, h1, smul_eq_mul] at h2
  have h4 : c * (v : R) * ((v⁻¹ : Rˣ) : R) = (v : R) * ((v⁻¹ : Rˣ) : R) := by rw [h2]
  rwa [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one] at h4

/-! ### The two orders of heights -/

/-- **The two orders of heights give one element.**  For every ring and every unit `v`, `v` times
the class of a rising loop around the puncture is `v⁻¹` times the class of a falling one: Muller's
boundary skein relation for the arc with both ends at one marked point. -/
theorem puncturedLoop_boundary_skein {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ k₀ k₁ : ℝ}
    (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) (hk : 2 < |k₀ - k₁|) (hgt : k₁ < k₀) :
    (v : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh) =
      ((v⁻¹ : Rˣ) : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle k₀ k₁ hk) :=
  PuncturedLoop.smul_mk_loopTangle_eq v hh hlt hk hgt

/-- **One class of the circle, whatever the order of heights.**  The boundary circle of the
punctured disc has a class which is, at once, `v` times the class of every rising loop around
the puncture and `v⁻¹` times the class of every falling one. -/
theorem exists_isEdgeClass_puncturedLoop_eq_of_lt_and_gt {R : Type*} [CommRing R] (v : Rˣ) :
    ∃ x, IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x ∧
      ∀ (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|),
        (h₀ < h₁ → x = (v : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
            Surface.FoldedDisc.punctured)
          ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
          (PuncturedLoop.loopTangle h₀ h₁ hh)) ∧
        (h₁ < h₀ → x = ((v⁻¹ : Rˣ) : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
            Surface.FoldedDisc.punctured)
          ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
          (PuncturedLoop.loopTangle h₀ h₁ hh)) := by
  have hlo : (2 : ℝ) < |0 - 3| := by norm_num
  have hhi : (2 : ℝ) < |3 - 0| := by norm_num
  refine ⟨_, isEdgeClass_puncturedLoop_of_lt v hlo (by norm_num), fun h₀ h₁ hh =>
    ⟨fun hlt => ?_, fun hgt => puncturedLoop_boundary_skein v hlo (by norm_num) hh hgt⟩⟩
  rw [puncturedLoop_boundary_skein v hlo (by norm_num) hhi (by norm_num),
    ← puncturedLoop_boundary_skein v hh hlt hhi (by norm_num)]

/-! ### The reversed punctured disc -/

/-- The mirror image of the folded triangle of the punctured disc has the same sides on the
same edges. -/
theorem side_puncturedDisc_mirrored :
    Surface.FoldedDisc.puncturedTriangulation.mirrored.side =
      Surface.FoldedDisc.triangulation.side := by
  funext f k
  fin_cases k <;> rfl

/-- The reversed punctured disc is triangulated by the mirror image of the folded triangle, and
there the boundary circle has its class, with the two powers of `v` exchanged: for the loop
around the puncture that falls from its start to its end, whose class takes the power `v⁻¹` on
the punctured disc, the class of the circle on the reversed disc is `v` times the class of the
loop. -/
theorem isEdgeClass_puncturedLoop_neg_mirrored_of_gt {R : Type*} [CommRing R] (v : Rˣ)
    {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) (hgt : h₁ < h₀) :
    IsEdgeClass (-(Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
      v Surface.FoldedDisc.puncturedTriangulation.mirrored 0
      ((v : R) • mk (-(Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) :=
  isEdgeClass_mirrored (isEdgeClass_puncturedLoop_neg_of_gt v hh hgt)

/-- On the reversed punctured disc, for the loop around the puncture that rises from its start
to its end, whose class takes the power `v` on the punctured disc, the class of the boundary
circle of the mirrored folded triangle is `v⁻¹` times the class of the loop. -/
theorem isEdgeClass_puncturedLoop_neg_mirrored_of_lt {R : Type*} [CommRing R] (v : Rˣ)
    {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) :
    IsEdgeClass (-(Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
      v Surface.FoldedDisc.puncturedTriangulation.mirrored 0
      (((v⁻¹ : Rˣ) : R) • mk (-(Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh)) :=
  isEdgeClass_mirrored (isEdgeClass_puncturedLoop_neg_of_lt v hh hlt)

/-- **On the reversed punctured disc every class of the boundary circle has the turns value
`v⁻¹`.**  Over a ring where `3 = 0`, for a unit `v` whose square is `-1`: whatever arc is taken
inside the mirrored folded triangle and whichever of its ends is the higher, the turns
functional takes the value `v⁻¹` on the class, where it takes the value `v` on the punctured
disc itself.  Reversing the orientation of the surface exchanges `v` and `v⁻¹`. -/
theorem arcTurnsFunctional_of_isEdgeClass_puncturedLoop_neg_mirrored {R : Type*} [CommRing R]
    {v : Rˣ} (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0)
    (x : MullerSkein (-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2))
    (h : IsEdgeClass (-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation.mirrored 0 x) :
    arcTurnsFunctional (-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) Surface.FoldedDisc.connectedComponentIn_compl_puncturedOpens
      Surface.FoldedDisc.continuous_puncturedToComplex Surface.FoldedDisc.puncturedToComplex_ne_zero
      hv h3 x = ((v⁻¹ : Rˣ) : R) := by
  obtain ⟨-, ⟨⟩, k, A, a, n, hside, harc, hA, hx, hexp⟩ := h
  rw [side_puncturedDisc_mirrored] at hside
  have aux : ∀ k : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) k = 0 → k = 0 := by decide
  obtain rfl : k = 0 := aux k hside
  have harc' : IsSideArc Surface.FoldedDisc.puncturedTriangulation () 0
      (fun p : ℝ × ℝ => a (1 - p.1, p.2)) := isSideArc_of_mirrored harc
  have hne0 : (a (0, 0)).2 ≠ (a (1, 0)).2 := by
    simpa only [sub_zero, sub_self] using (height_ne_of_isSideArc_punctured harc').symm
  have hsm : Surface.FoldedDisc.puncturedTriangulation.mirrored.IsSmooth (𝓡∂ 2)
      ((-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured).restrictOpens Surface.FoldedDisc.puncturedOpens) :=
    isSmooth_puncturedDisc.mirrored
  have hexp' := (isSimultaneousExponent_iff_of_isSmooth hsm hne0).1 hexp
  rw [side_puncturedDisc_mirrored] at hexp'
  have hchain := hexp'.1 MarkedLoop.transGen_cornerGlued
  have hA' : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => fun p : ℝ × ℝ => a (1 - p.1, p.2)) :=
    hA.trans (congrArg (fun B => bandSet (fun i : Fin 0 => i.elim0) ∪ B)
      (arcBandSet_reverse (fun _ : Fin 1 => a)).symm)
  have hturn := isArcTurns_of_isSideArc_punctured harc' hA'
  have hne := height_ne_of_isSideArc_punctured harc'
  simp only [sub_zero, sub_self] at hturn hne
  rcases lt_or_gt_of_ne hne with hgt | hlt
  · rw [hx, hchain.1 hgt, zpow_neg_one, map_smul, arcTurnsFunctional_mk,
      (hturn.1 hgt).arcTurnsValue_eq R]
    simp
  · rw [hx, hchain.2 hlt, zpow_one, map_smul, arcTurnsFunctional_mk,
      (hturn.2 hlt).arcTurnsValue_eq R, inv_eq_neg_of_sq_eq_neg_one hv]
    simp

/-- **With the same triangle, reversing the surface exchanges `v` and `v⁻¹`.**  The folded
triangle of the punctured disc is negatively oriented for the reversed disc, and the turns
functional takes the value `v⁻¹` on every class of the boundary circle there, as it does for
the mirror image of the triangle. -/
theorem arcTurnsFunctional_of_isEdgeClass_puncturedLoop_neg {R : Type*} [CommRing R]
    {v : Rˣ} (hv : ((v ^ 2 : Rˣ) : R) = -1) (h3 : (3 : R) = 0)
    (x : MullerSkein (-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2))
    (h : IsEdgeClass (-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x) :
    arcTurnsFunctional (-(Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured) Surface.FoldedDisc.connectedComponentIn_compl_puncturedOpens
      Surface.FoldedDisc.continuous_puncturedToComplex Surface.FoldedDisc.puncturedToComplex_ne_zero
      hv h3 x = ((v⁻¹ : Rˣ) : R) :=
  arcTurnsFunctional_of_isEdgeClass_puncturedLoop_neg_mirrored hv h3 x (isEdgeClass_mirrored h)

/-! ### The bar involution -/

/-- Negating both heights changes the sign of the exponent of the ends. -/
theorem isEndExponent_neg_heights {side : F → Fin 3 → E} {f : F} {k : Fin 3} {h₀ h₁ : ℝ} {n : ℤ}
    (h : IsEndExponent side f k h₀ h₁ n) : IsEndExponent side f k (-h₀) (-h₁) (-n) := by
  obtain ⟨a1, a2, a3⟩ := isEndExponent_swap h
  exact ⟨fun hc => ⟨fun hh => (a1 hc).1 (neg_lt_neg_iff.1 hh),
      fun hh => (a1 hc).2 (neg_lt_neg_iff.1 hh)⟩,
    fun hc => ⟨fun hh => (a2 hc).1 (neg_lt_neg_iff.1 hh),
      fun hh => (a2 hc).2 (neg_lt_neg_iff.1 hh)⟩, a3⟩

/-- Negating both heights changes the sign of the exponent of the simultaneous ends. -/
theorem isSimultaneousExponent_neg_heights {f : F} {k : Fin 3} {h₀ h₁ : ℝ} {n : ℤ}
    (h : IsSimultaneousExponent o T f k h₀ h₁ n) :
    IsSimultaneousExponent o T f k (-h₀) (-h₁) (-n) := by
  rcases h with ⟨hv, hn⟩ | ⟨hh, o', hs, hb⟩
  · exact Or.inl ⟨hv.imp id fun e => congrArg Neg.neg e, by rw [hn, neg_zero]⟩
  · refine Or.inr ⟨fun e => hh (neg_inj.1 e), o', hs, ?_⟩
    rcases hb with ⟨hp, he⟩ | ⟨hm, he⟩
    · exact Or.inl ⟨hp, isEndExponent_neg_heights he⟩
    · exact Or.inr ⟨hm, isEndExponent_neg_heights he⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The mirror image of an arc along a side is an arc along the same side. -/
theorem isSideArc_mirroredBand {f : F} {k : Fin 3} {a : ℝ × ℝ → S × ℝ}
    (h : IsSideArc T f k a) : IsSideArc T f k (mirroredBand a) := by
  obtain ⟨c, hparam, hc, hrest⟩ := h
  refine ⟨c, ?_, fun t ht => ⟨(hc t ht).1, fun s hs => ?_⟩, hrest⟩
  · have h := isTangleParam_mirroredBand hparam
    rwa [show (fun i : Fin 0 => mirroredBand (S := S) (i.elim0)) =
      (fun i : Fin 0 => i.elim0) from funext fun i => i.elim0] at h
  · rw [mirroredBand_apply]
    exact (hc t ht).2 (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩

/-- `G` is the bar involution over the homomorphism `σ` of coefficients: it is `σ`-semilinear and
sends the class of a tangle to the class of its image under the reflection of the heights.  For
Laurent polynomials in `v` and `σ v = v⁻¹` this is Muller's bar involution. -/
structure IsBar {M : Set S} {R R' : Type*} [CommRing R] [CommRing R'] {q : Rˣ} {q' : R'ˣ}
    (σ : R →+* R') (G : MullerSkein o M R q →+ MullerSkein o M R' q') : Prop where
  map_mk : ∀ A, G (mk o M R q A) = mk o M R' q' A.reflect
  map_smul : ∀ (r : R) (y : MullerSkein o M R q), G (r • y) = σ r • G y

/-- **The bar involution carries classes of edges to classes of edges.**  Let `σ v = v'⁻¹`.  The
image of a class of an edge is a class of the same edge: the reflection exchanges the higher
and the lower end, and `σ` exchanges the two powers of `v`. -/
theorem isEdgeClass_mirror {R' : Type*} [CommRing R'] {v' : R'ˣ} {σ : R →+* R'}
    (hv : σ (v : R) = ((v'⁻¹ : R'ˣ) : R'))
    {G : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2) →+ MullerSkein o ((U : Set S)ᶜ) R' (v' ^ 2)}
    (hG : IsBar σ G) (h : IsEdgeClass o v T e x) : IsEdgeClass o v' T e (G x) := by
  obtain ⟨hG, hsmul⟩ := hG
  obtain ⟨hU, f, k, A, a, n, hside, harc, hA, rfl, hn⟩ := h
  refine ⟨hU, f, k, A.reflect, mirroredBand a, -n, hside, isSideArc_mirroredBand harc, ?_, ?_,
    ?_⟩
  · rw [StatedTangle.reflect_fst, hA, ← bandSystemSet_mirroredBand,
      show (fun i : Fin 0 => mirroredBand (S := S) (i.elim0)) =
        (fun i : Fin 0 => i.elim0) from funext fun i => i.elim0]
  · rw [hsmul, hG]
    congr 1
    have hu : Units.map (σ : R →* R') v = v'⁻¹ := Units.ext hv
    have h2 := congrArg (fun u : R'ˣ => ((u ^ n : R'ˣ) : R')) hu
    simp only [← map_zpow, inv_zpow', Units.coe_map] at h2
    exact h2
  · simpa only [mirroredBand_apply, neg_zero] using isSimultaneousExponent_neg_heights hn

/-- The mirror image of the loop around the puncture is the loop with the heights negated. -/
theorem reflect_puncturedLoopTangle (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|)
    (hh' : 2 < |-h₀ - -h₁|) :
    (PuncturedLoop.loopTangle h₀ h₁ hh).reflect = PuncturedLoop.loopTangle (-h₀) (-h₁) hh' := by
  refine StatedTangle.ext_of_fst_eq ?_
  rw [StatedTangle.reflect_fst]
  change heightMirror '' bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1) =
    bandSystemSet (fun i : Fin 0 => i.elim0)
      (fun _ : Fin 1 => verticalBand PuncturedLoop.loop (fun t => -h₀ + (-h₁ - -h₀) * t) 1)
  rw [← bandSystemSet_mirroredBand,
    show (fun i : Fin 0 => mirroredBand (S := Surface.FoldedDisc.punctured) (i.elim0)) =
      (fun i : Fin 0 => i.elim0) from funext fun i => i.elim0]
  congr 1
  funext j p
  obtain ⟨t, u⟩ := p
  refine Prod.ext ?_ ?_
  · simp [mirroredBand_apply, verticalBand]
  · simp [mirroredBand_apply, verticalBand]
    ring

/-- The skein algebra of the disc with a puncture and one marked point, at `q = v ^ 2`. -/
abbrev PuncturedSkein (R : Type*) [CommRing R] (v : Rˣ) : Type _ :=
  MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
    ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)

/-- The class of the loop around the puncture from the height `h₀` to the height `h₁`. -/
noncomputable abbrev loopSkein {R : Type*} [CommRing R] (v : Rˣ) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) :
    PuncturedSkein R v :=
  mk _ _ R (v ^ 2) (PuncturedLoop.loopTangle h₀ h₁ hh)

/-- **The bar involution fixes the class of the circle, and that fixes the power of `v`.**
When `σ v = v⁻¹`, the map `G` fixes `v` times the class of a rising loop around the puncture,
which is the class of the circle, by the boundary skein relation; it multiplies `v⁻¹` times
that class, the element with the opposite convention, by `v ^ 4`.  Muller defines the class of
an arc as the only multiple of an ordered version of it that the bar involution fixes. -/
theorem mirror_puncturedLoop {R : Type*} [CommRing R] (v : Rˣ) {σ : R →+* R}
    (hv : σ (v : R) = ((v⁻¹ : Rˣ) : R)) (G : PuncturedSkein R v →+ PuncturedSkein R v)
    (hG : IsBar σ G) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) :
    G ((v : R) • loopSkein v hh) = (v : R) • loopSkein v hh ∧
      G (((v⁻¹ : Rˣ) : R) • loopSkein v hh) =
        ((v ^ 4 : Rˣ) : R) • (((v⁻¹ : Rˣ) : R) • loopSkein v hh) := by
  obtain ⟨hG, hsmul⟩ := hG
  have hh' : 2 < |-h₀ - -h₁| := by
    rwa [show -h₀ - -h₁ = -(h₀ - h₁) by ring, abs_neg]
  have hsk := puncturedLoop_boundary_skein v hh hlt hh' (neg_lt_neg hlt)
  have hv' : σ ((v⁻¹ : Rˣ) : R) = (v : R) := by
    have hu : Units.map (σ : R →* R) v = v⁻¹ := Units.ext hv
    have h2 := congrArg (fun u : Rˣ => ((u⁻¹ : Rˣ) : R)) hu
    simpa using h2
  refine ⟨?_, ?_⟩
  · rw [hsmul, hG, hv, reflect_puncturedLoopTangle h₀ h₁ hh hh']
    exact hsk.symm
  · rw [hsmul, hG, hv', reflect_puncturedLoopTangle h₀ h₁ hh hh', smul_smul,
      show ((v ^ 4 : Rˣ) : R) * ((v⁻¹ : Rˣ) : R) = ((v ^ 2 : Rˣ) : R) * (v : R) by
        rw [← Units.val_mul, ← Units.val_mul]
        congr 1
        group,
      ← smul_smul, hsk, smul_smul]
    congr 1
    rw [← Units.val_mul]
    congr 1
    group

open LaurentPolynomial in
/-- For Muller's ring `ℤ[T;T⁻¹]` with `v = T` and `T ↦ T⁻¹` the bar involution exists, it is an
involution that reverses products, and it fixes the class of the circle. -/
theorem exists_mirror_fixes_puncturedLoop {v : ℤ[T;T⁻¹]ˣ}
    (hv : (v : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) (hlt : h₀ < h₁) :
    ∃ G : PuncturedSkein ℤ[T;T⁻¹] v →+ PuncturedSkein ℤ[T;T⁻¹] v,
      Function.Involutive G ∧ (∀ x y, G (x * y) = G y * G x) ∧
        G ((v : ℤ[T;T⁻¹]) • loopSkein v hh) = (v : ℤ[T;T⁻¹]) • loopSkein v hh := by
  have hσ : (invert (R := ℤ)).toRingEquiv.toRingHom (v : ℤ[T;T⁻¹]) =
      ((v⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [hv]
    change invert (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) * LaurentPolynomial.T 1 = 1
    rw [invert_T, ← T_add]
    simp
  have hq : (invert (R := ℤ)).toRingEquiv.toRingHom ((v ^ 2 : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) =
      (((v ^ 2)⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) := by
    rw [Units.val_pow_eq_pow_val, map_pow, hσ, ← Units.val_pow_eq_pow_val, inv_pow]
  obtain ⟨G, hG, hsmul, hmul, -⟩ := exists_mirror
    ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
    ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ)
    (invert (R := ℤ)).toRingEquiv.toRingHom hq
  exact ⟨G, mirror_involutive hG hsmul fun p => invert.symm_apply_apply p, hmul,
    (mirror_puncturedLoop v hσ G ⟨hG, hsmul⟩ hh hlt).1⟩

/-! ### Exactly one class for the loop -/

/-- **One class, for every ring and every unit.**  An element is a class of the boundary circle
of the punctured disc exactly when it is `v` times the class of the loop that rises from the
height `0` to the height `3`: whatever arc is taken in the folded triangle, whatever its width
and whichever of its ends is the higher, the element is the same. -/
theorem isEdgeClass_puncturedLoop_iff {R : Type*} [CommRing R] (v : Rˣ)
    (x : MullerSkein ((Manifold.ClosedBall.orientation 2).restrictOpens
        Surface.FoldedDisc.punctured)
      ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)) :
    IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens Surface.FoldedDisc.punctured)
        v Surface.FoldedDisc.puncturedTriangulation 0 x ↔
      x = (v : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle 0 3 (by norm_num)) := by
  have hlo : (2 : ℝ) < |0 - 3| := by norm_num
  have hhi : (2 : ℝ) < |3 - 0| := by norm_num
  refine ⟨?_, fun h => h ▸ isEdgeClass_puncturedLoop_of_lt v hlo (by norm_num)⟩
  rintro ⟨-, ⟨⟩, k, A, a, n, hside, harc, hA, hx, hexp⟩
  have aux : ∀ k : Fin 3, (![0, 1, 1] : Fin 3 → Fin 2) k = 0 → k = 0 := by decide
  obtain rfl : k = 0 := aux k hside
  have hne := height_ne_of_isSideArc_punctured harc
  -- an arc along the circle gives the element of the loop with its ends in the same order
  have key : ∀ (h₀ h₁ : ℝ) (hh : 2 < |h₀ - h₁|) (m : ℤ),
      0 < ((a (0, 0)).2 - (a (1, 0)).2) * (h₀ - h₁) →
      IsEndExponent Surface.FoldedDisc.puncturedTriangulation.side () 0 h₀ h₁ m →
      x = ((v ^ m : Rˣ) : R) • mk ((Manifold.ClosedBall.orientation 2).restrictOpens
          Surface.FoldedDisc.punctured)
        ((Surface.FoldedDisc.puncturedOpens : Set Surface.FoldedDisc.punctured)ᶜ) R (v ^ 2)
        (PuncturedLoop.loopTangle h₀ h₁ hh) := by
    intro h₀ h₁ hh m hord hm
    have e0 : (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (0, 0)).2 = h₀ := by
      simp
    have e1 : (verticalBand PuncturedLoop.loop (fun t => h₀ + (h₁ - h₀) * t) 1 (1, 0)).2 = h₁ := by
      simp
    have hne' : h₀ ≠ h₁ := by
      rintro rfl
      simp at hord
    rw [hx]
    refine smul_mk_eq_of_isSideArc_of_cornerPairChart (f := ()) (k := 0)
      ⟨PuncturedLoop.isCornerPairChart_cornerMap, PuncturedLoop.cornerMap_eq_faceMap⟩
      (fun _ => ?_) ⟨harc, hA, hexp⟩ ⟨isSideArc_puncturedLoop h₀ h₁ hh, rfl, ?_⟩
    · rwa [e0, e1]
    · rw [e0, e1]
      exact (isSimultaneousExponent_iff_of_isSmooth isSmooth_puncturedDisc hne').2 hm
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [key 0 3 hlo 1 (mul_pos_of_neg_of_neg (by linarith) (by norm_num))
      (isEndExponent_loop_of_lt (by norm_num)), zpow_one]
  · rw [key 3 0 hhi (-1) (mul_pos (by linarith) (by norm_num))
      (isEndExponent_loop_of_gt (by norm_num)), zpow_neg_one,
      puncturedLoop_boundary_skein v hlo (by norm_num) hhi (by norm_num)]

/-- The boundary circle of the punctured disc has exactly one class, over every ring and for
every unit `v`. -/
theorem existsUnique_isEdgeClass_puncturedLoop {R : Type*} [CommRing R] (v : Rˣ) :
    ∃! x, IsEdgeClass ((Manifold.ClosedBall.orientation 2).restrictOpens
      Surface.FoldedDisc.punctured) v Surface.FoldedDisc.puncturedTriangulation 0 x :=
  ⟨_, (isEdgeClass_puncturedLoop_iff v _).2 rfl, fun _ h => (isEdgeClass_puncturedLoop_iff v _).1 h⟩

/-- Every class of the boundary circle is fixed by the bar involution, as Muller asks of the
class with simultaneous ends. -/
theorem mirror_eq_self_of_isEdgeClass_puncturedLoop {R : Type*} [CommRing R] (v : Rˣ)
    {σ : R →+* R} (hv : σ (v : R) = ((v⁻¹ : Rˣ) : R))
    (G : PuncturedSkein R v →+ PuncturedSkein R v) (hG : IsBar σ G) (x : PuncturedSkein R v)
    (h : IsEdgeClass _ v Surface.FoldedDisc.puncturedTriangulation 0 x) : G x = x :=
  (existsUnique_isEdgeClass_puncturedLoop v).unique (isEdgeClass_mirror hv hG h) h

/-! ### The marked annulus -/

section Annulus

open Surface.CutExamples (Annulus)

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- On the annulus with one marked point on each boundary circle, cut into two triangles, each of
the four edges has a class, for either orientation. -/
theorem exists_isEdgeClass_annulus (o : Manifold.Orientation (𝓡∂ 2) Annulus) (e : Fin 4) :
    ∃ x, IsEdgeClass o v AnnulusTriangles.triangulation e x := by
  obtain ⟨f, k, rfl⟩ : ∃ f k, AnnulusTriangles.triangulation.side f k = e := by
    revert e; show ∀ e, ∃ f k, AnnulusTriangles.side f k = e; decide
  obtain ⟨P, hPU, hPeq, hPlim⟩ := AnnulusTriangles.triangulation.exists_vertexPoint
    (by rw [AnnulusTriangles.compl_opens]; exact Set.toFinite _)
  obtain ⟨a, ha, -, -⟩ := IsSideArc.exists_heights (T := AnnulusTriangles.triangulation)
    (AnnulusTriangles.isCornerPairChart_point f k)
    (fun p hp => (AnnulusTriangles.faceMap_coe f ⟨_, _⟩).symm)
    (AnnulusTriangles.point_planeVertex_notMem f k)
    (AnnulusTriangles.point_planeVertex_notMem f (k + 1)) (σ := 3) (by norm_num)
  exact exists_isEdgeClass_of_isBoundaryVertex AnnulusTriangles.compl_opens_subset_boundary
    AnnulusTriangles.isSmooth_triangulation
    (AnnulusTriangles.triangulation.isBoundaryVertex_of_vertexPoint_mem_boundary
      (by rw [AnnulusTriangles.compl_opens]; exact Set.toFinite _) hPU hPeq hPlim
      (AnnulusTriangles.compl_opens_subset_boundary (hPU (f, k)))) ha

/-- Each of the four edges of the marked annulus, the two inner arcs included, has exactly one
class for either orientation, whichever face the arc is pushed into. -/
theorem existsUnique_isEdgeClass_annulus
    (o : Manifold.Orientation (𝓡∂ 2) Annulus) (e : Fin 4) :
    ∃! x, IsEdgeClass o v AnnulusTriangles.triangulation e x := by
  obtain ⟨x, hx⟩ := exists_isEdgeClass_annulus v o e
  exact ⟨x, hx, fun y hy => AnnulusTriangles.eq_of_isEdgeClass hy hx⟩

/-- **The class of a boundary circle of the marked annulus.**  For any arc along the circle it is
`v` times the class of the arc when the arc rises from the start of the circle to its end, the
start being clockwise to the end, and `v⁻¹` times it when the arc falls. -/
theorem isEdgeClass_annulus_circle_iff {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 2 ∨ AnnulusTriangles.side f k = 3)
    {a : ℝ × ℝ → Annulus × ℝ}
    {A : MarkedTangle (𝓡∂ 2) ((AnnulusTriangles.opens : Set Annulus)ᶜ)}
    (ha : IsSideArc AnnulusTriangles.triangulation f k a)
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (x : MullerSkein AnnulusTriangles.orientation ((AnnulusTriangles.opens : Set Annulus)ᶜ) R
      (v ^ 2)) :
    ((a (0, 0)).2 < (a (1, 0)).2 →
      (IsEdgeClass AnnulusTriangles.orientation v AnnulusTriangles.triangulation
          (AnnulusTriangles.side f k) x ↔
        x = (v : R) • mk AnnulusTriangles.orientation ((AnnulusTriangles.opens : Set Annulus)ᶜ) R
          (v ^ 2) A)) ∧
    ((a (1, 0)).2 < (a (0, 0)).2 →
      (IsEdgeClass AnnulusTriangles.orientation v AnnulusTriangles.triangulation
          (AnnulusTriangles.side f k) x ↔
        x = ((v⁻¹ : Rˣ) : R) • mk AnnulusTriangles.orientation
          ((AnnulusTriangles.opens : Set Annulus)ᶜ) R (v ^ 2) A)) := by
  have hchain := transGen_annulusSide_circle (f := f) (k := k) hk
  have key : ∀ n : ℤ, (a (0, 0)).2 ≠ (a (1, 0)).2 →
      IsEndExponent AnnulusTriangles.side f k (a (0, 0)).2 (a (1, 0)).2 n →
      (IsEdgeClass AnnulusTriangles.orientation v AnnulusTriangles.triangulation
          (AnnulusTriangles.side f k) x ↔
        x = ((v ^ n : Rˣ) : R) • mk AnnulusTriangles.orientation
          ((AnnulusTriangles.opens : Set Annulus)ᶜ) R (v ^ 2) A) := by
    intro n hne hn
    have h : IsEdgeClass AnnulusTriangles.orientation v AnnulusTriangles.triangulation
        (AnnulusTriangles.side f k) (((v ^ n : Rˣ) : R) • mk AnnulusTriangles.orientation
          ((AnnulusTriangles.opens : Set Annulus)ᶜ) R (v ^ 2) A) :=
      ⟨AnnulusTriangles.compl_opens_subset_boundary, f, k, A, a, n, rfl, ha, hA, rfl,
        (isSimultaneousExponent_iff_of_isSmooth AnnulusTriangles.isSmooth_triangulation hne).2 hn⟩
    exact ⟨fun hx =>
        (existsUnique_isEdgeClass_annulus v AnnulusTriangles.orientation _).unique hx h,
      fun hx => hx ▸ h⟩
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · rw [key 1 hlt.ne ⟨fun _ => ⟨fun h => absurd h hlt.asymm, fun _ => rfl⟩,
      fun h => absurd h hchain.2, fun h => absurd hchain.1 h⟩, zpow_one]
  · rw [key (-1) hgt.ne' ⟨fun _ => ⟨fun _ => rfl, fun h => absurd h hgt.asymm⟩,
      fun h => absurd h hchain.2, fun h => absurd hchain.1 h⟩, zpow_neg_one]

/-- Muller's boundary skein relation on the marked annulus: `v` times a rising arc along a
boundary circle is `v⁻¹` times a falling one. -/
theorem boundary_skein_annulus {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 2 ∨ AnnulusTriangles.side f k = 3) :
    ∃ (a b : ℝ × ℝ → Annulus × ℝ)
      (A B : MarkedTangle (𝓡∂ 2) ((AnnulusTriangles.opens : Set Annulus)ᶜ)),
      IsSideArc AnnulusTriangles.triangulation f k a ∧
      IsSideArc AnnulusTriangles.triangulation f k b ∧
      (a (0, 0)).2 < (a (1, 0)).2 ∧ (b (1, 0)).2 < (b (0, 0)).2 ∧
      A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) ∧
      B.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b) ∧
      (v : R) • mk AnnulusTriangles.orientation ((AnnulusTriangles.opens : Set Annulus)ᶜ) R
          (v ^ 2) A =
        ((v⁻¹ : Rˣ) : R) • mk AnnulusTriangles.orientation
          ((AnnulusTriangles.opens : Set Annulus)ᶜ) R (v ^ 2) B := by
  have arc := fun (σ : ℝ) (hσ : 2 < |σ|) => IsSideArc.exists_heights
    (T := AnnulusTriangles.triangulation) (AnnulusTriangles.isCornerPairChart_point f k)
    (fun p hp => (AnnulusTriangles.faceMap_coe f ⟨_, _⟩).symm)
    (AnnulusTriangles.point_planeVertex_notMem f k)
    (AnnulusTriangles.point_planeVertex_notMem f (k + 1)) hσ
  obtain ⟨a, ha, a0, a1⟩ := arc 3 (by norm_num)
  obtain ⟨b, hb, b0, b1⟩ := arc (-3) (by norm_num)
  have hA : (arcTangle ha.choose_spec.1 () ()).1.1 =
      bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a) :=
    (arcTangle_bands ha.choose_spec.1 () ()).trans (bandSystemSet_fin_zero_one _ a).symm
  have hB : (arcTangle hb.choose_spec.1 () ()).1.1 =
      bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b) :=
    (arcTangle_bands hb.choose_spec.1 () ()).trans (bandSystemSet_fin_zero_one _ b).symm
  refine ⟨a, b, _, _, ha, hb, by rw [a0, a1]; norm_num, by rw [b0, b1]; norm_num, hA, hB, ?_⟩
  exact ((isEdgeClass_annulus_circle_iff v hk hb hB _).2 (by rw [b0, b1]; norm_num)).1
    (((isEdgeClass_annulus_circle_iff v hk ha hA _).1 (by rw [a0, a1]; norm_num)).2 rfl)

/-- With the annulus turned over, the end of a boundary circle is clockwise to its start, and a
rising arc carries `v⁻¹`. -/
theorem isEdgeClass_annulus_circle_neg {f : Fin 2} {k : Fin 3}
    (hk : AnnulusTriangles.side f k = 2 ∨ AnnulusTriangles.side f k = 3)
    {a : ℝ × ℝ → Annulus × ℝ}
    {A : MarkedTangle (𝓡∂ 2) ((AnnulusTriangles.opens : Set Annulus)ᶜ)}
    (ha : IsSideArc AnnulusTriangles.triangulation f k a)
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hlt : (a (0, 0)).2 < (a (1, 0)).2)
    (x : MullerSkein (-AnnulusTriangles.orientation) ((AnnulusTriangles.opens : Set Annulus)ᶜ) R
      (v ^ 2)) :
    IsEdgeClass (-AnnulusTriangles.orientation) v AnnulusTriangles.triangulation
        (AnnulusTriangles.side f k) x ↔
      x = ((v⁻¹ : Rˣ) : R) • mk (-AnnulusTriangles.orientation)
        ((AnnulusTriangles.opens : Set Annulus)ᶜ) R (v ^ 2) A := by
  have hchain := transGen_annulusSide_circle (f := f) (k := k) hk
  have hexp : IsEndExponent AnnulusTriangles.side f k (a (0, 0)).2 (a (1, 0)).2 1 :=
    ⟨fun _ => ⟨fun h => absurd h hlt.asymm, fun _ => rfl⟩, fun h => absurd h hchain.2,
      fun h => absurd hchain.1 h⟩
  have hoo : -(-AnnulusTriangles.orientation) = AnnulusTriangles.orientation :=
    Manifold.Orientation.ext fun p => neg_neg (AnnulusTriangles.orientation.toFun p)
  have h : IsEdgeClass (-AnnulusTriangles.orientation) v AnnulusTriangles.triangulation
      (AnnulusTriangles.side f k) (((v⁻¹ : Rˣ) : R) • mk (-AnnulusTriangles.orientation)
        ((AnnulusTriangles.opens : Set Annulus)ᶜ) R (v ^ 2) A) := by
    refine ⟨AnnulusTriangles.compl_opens_subset_boundary, f, k, A, a, -1, rfl, ha, hA,
      by rw [zpow_neg_one], (isSimultaneousExponent_iff_of_isSmooth_neg ?_ hlt.ne).2 ?_⟩
    · rw [hoo]; exact AnnulusTriangles.isSmooth_triangulation
    · rw [neg_neg]; exact hexp
  exact ⟨fun hx =>
      (existsUnique_isEdgeClass_annulus v (-AnnulusTriangles.orientation) _).unique hx h,
    fun hx => hx ▸ h⟩

end Annulus

end Skein.MullerSkeinSanity
