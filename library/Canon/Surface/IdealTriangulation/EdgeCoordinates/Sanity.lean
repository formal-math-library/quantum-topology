/-
Tests for the edge coordinates of `Canon.Surface.IdealTriangulation.EdgeCoordinates`.
-/
import Canon.Surface.IdealTriangulation.EdgeCoordinates
import Canon.Surface.IdealTriangulation.NormalPosition
import Canon.Surface.DiagramWeight
import Canon.Surface.Multicurve
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.Intersection
import Canon.Lemmas.Surface.IdealTriangulation
import Canon.Lemmas.Surface.IdealTriangulationEdges
import Canon.Lemmas.Surface.PuncturedTorusArcs
import Canon.Lemmas.Surface.PuncturedTorusSlope
import Canon.Lemmas.Surface.PuncturedTorusTriangulation
import Canon.Lemmas.Surface.PuncturedTorusShear

/-!
# Tests for `Surface.IdealTriangulation.edgeCoordinates`

* The least number of common points: the coordinate at an edge is the least number of points of
  `α' ∩ e` for the sets `α'` isotopic to `α`, the edge `e` staying in place; it is at most the
  number of points of `α` on the edge, and `0` when `α` is off the edge.  The coordinates do not
  change when `α` is moved by an isotopy with compact support, so that they are defined on
  isotopy classes; the empty diagram has the coordinates `0`.
* The coordinate datum: renaming the edges permutes the coordinates; reflecting the triangles
  does not change them; a homeomorphism carries them along.  The sum of the coordinates is the
  weight of the diagram, and the coordinates of a diagram in normal position are the numbers of
  its points on the edges.
* The once-punctured torus with the ideal triangulation
  `Surface.IdealTriangulation.puncturedTorus`, a coordinate datum with `r = 3`, whose edges are
  the arcs of the meridian, the longitude and the diagonal: the simple diagram `Circle × {-1}`
  has the edge coordinates `(0, 1, 1)` and the graph of `z ↦ -z ^ 2`, a closed curve of slope
  `(1, 2)`, has the edge coordinates `(2, 1, 1)`, so that the two diagrams are not isotopic;
  the graph of `z ↦ exp (Re z)` has the coordinate `0` at the arc of the meridian, which it
  meets.
-/

noncomputable section

namespace Surface

namespace IdealTriangulation

namespace EdgeCoordinatesSanity

open Set

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-! ### The least number of common points -/

/-- The coordinate at an edge is the least number of points of `α' ∩ e`, for the sets `α'`
isotopic to `α` by an isotopy with compact support, the arc `e` of the edge staying in place. -/
theorem edgeCoordinates_apply_eq_iInf (α : Set S) (e : E) :
    T.edgeCoordinates α e =
      ⨅ (α' : Set S) (_ : IsotopicWithCompactSupport α α'), (α' ∩ T.edgeSet e).encard := by
  apply le_antisymm
  · exact le_iInf fun α' => le_iInf fun hα' =>
      geometricIntersection_le_encard_inter hα' (IsotopicWithCompactSupport.refl _)
  · obtain ⟨α', hα', hcard⟩ := exists_isotopic_encard_inter_eq (T.edgeSet e) α
    unfold edgeCoordinates
    rw [geometricIntersection_comm α, ← hcard, inter_comm]
    exact iInf_le_of_le α' (iInf_le _ hα')

/-- The coordinate at an edge is at most the number of points of the set on the edge. -/
theorem edgeCoordinates_apply_le_encard (α : Set S) (e : E) :
    T.edgeCoordinates α e ≤ (α ∩ T.edgeSet e).encard :=
  geometricIntersection_le_encard_inter_self α (T.edgeSet e)

/-- A set which does not meet an edge has the coordinate `0` at this edge. -/
theorem edgeCoordinates_apply_eq_zero_of_disjoint {α : Set S} {e : E}
    (h : Disjoint α (T.edgeSet e)) : T.edgeCoordinates α e = 0 :=
  geometricIntersection_eq_zero_of_disjoint_self h

/-- **Isotopy classes.**  The edge coordinates do not change when the set is moved by an
isotopy with compact support: they are defined on the isotopy classes of simple diagrams. -/
theorem edgeCoordinates_congr {α α' : Set S} (h : IsotopicWithCompactSupport α α') :
    T.edgeCoordinates α = T.edgeCoordinates α' :=
  funext fun e => geometricIntersection_congr_left h (T.edgeSet e)

/-- Sets with different edge coordinates are not isotopic. -/
theorem not_isotopic_of_edgeCoordinates_ne {α α' : Set S}
    (h : T.edgeCoordinates α ≠ T.edgeCoordinates α') : ¬ IsotopicWithCompactSupport α α' :=
  fun hiso => h (edgeCoordinates_congr T hiso)

/-- The empty diagram has the edge coordinates `0`. -/
theorem edgeCoordinates_empty : T.edgeCoordinates (∅ : Set S) = 0 :=
  funext fun e => geometricIntersection_empty_left (T.edgeSet e)

/-! ### The coordinate datum -/

/-- Renaming the edges of the triangulation permutes the coordinates: the coordinate at the
edge `σ e` of the renamed triangulation is the coordinate at `e`. -/
theorem edgeCoordinates_relabel {E' : Type*} (σ : E ≃ E') (α : Set S) (e : E) :
    (T.relabel σ).edgeCoordinates α (σ e) = T.edgeCoordinates α e := by
  unfold edgeCoordinates
  rw [T.relabel_edgeSet σ e]

/-- Reflecting the triangles, which reverses the order of the sides of every face, does not
change the edge coordinates. -/
theorem edgeCoordinates_mirrored (α : Set S) :
    T.mirrored.edgeCoordinates α = T.edgeCoordinates α :=
  funext fun e => by
    unfold edgeCoordinates
    rw [T.mirrored_edgeSet e]

/-- A homeomorphism carries the edge coordinates along: the image of a set has, relative to
the transported triangulation, the edge coordinates of the set. -/
theorem edgeCoordinates_congr_homeomorph {S' : Type*} [TopologicalSpace S'] (h : S ≃ₜ S')
    (α : Set S) : (T.congr h).edgeCoordinates (h '' α) = T.edgeCoordinates α :=
  funext fun e => by
    unfold edgeCoordinates
    rw [T.congr_edgeSet h e]
    exact geometricIntersection_image h α (T.edgeSet e)

open Classical in
/-- The sum of the edge coordinates is the weight of the set with respect to the edges of the
triangulation (`Surface.diagramWeight`). -/
theorem sum_edgeCoordinates [Fintype E] (α : Set S) :
    ∑ e, T.edgeCoordinates α e = diagramWeight (Finset.univ.image T.edgeSet) α :=
  (T.sum_image_edgeSet fun a => geometricIntersection α a).symm

/-- The edge coordinates of a diagram in normal position with respect to the triangulation
(`Surface.IdealTriangulation.IsNormalPosition`) are the numbers of its points on the edges. -/
theorem edgeCoordinates_of_isNormalPosition {α : Set S} (h : T.IsNormalPosition α) (e : E) :
    T.edgeCoordinates α e = (α ∩ T.edgeSet e).encard := by
  rw [h.2 e]
  exact geometricIntersection_comm _ _

/-! ### The once-punctured torus with its ideal triangulation -/

/-- **The source's setting.**  The ideal triangulation of the once-punctured torus by the arcs
of the meridian, of the longitude and of the diagonal is a coordinate datum with `r = 3`.  The
simple diagram `Circle × {-1}` has the edge coordinates `(0, 1, 1)`. -/
theorem edgeCoordinates_puncturedTorus_neg_meridian :
    puncturedTorus.edgeCoordinates
      {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} = ![0, 1, 1] := by
  funext e
  fin_cases e
  · show geometricIntersection _ (puncturedTorus.edgeSet 0) = 0
    rw [puncturedTorus_edgeSet_zero]
    exact geometricIntersection_puncturedTorus_neg_meridian_meridian_arc
  · show geometricIntersection _ (puncturedTorus.edgeSet 1) = 1
    rw [puncturedTorus_edgeSet_one]
    exact geometricIntersection_puncturedTorus_neg_meridian_longitude_arc
  · show geometricIntersection _ (puncturedTorus.edgeSet 2) = 1
    rw [puncturedTorus_edgeSet_two]
    exact geometricIntersection_puncturedTorus_neg_meridian_diagonal_arc

/-- The diagram of the preceding test is a simple diagram of the punctured torus. -/
theorem isMulticurve_puncturedTorus_neg_meridian' :
    IsMulticurve {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1} :=
  isMulticurve_puncturedTorus_neg_meridian

/-- **A coordinate greater than `1`.**  The graph of `z ↦ -z ^ 2`, a closed curve of slope
`(1, 2)` of the once-punctured torus, has the edge coordinates `(2, 1, 1)`. -/
theorem edgeCoordinates_puncturedTorus_negSq :
    puncturedTorus.edgeCoordinates
      {x : Surface.puncturedTorus |
        (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} = ![2, 1, 1] := by
  funext e
  fin_cases e
  · show geometricIntersection _ (puncturedTorus.edgeSet 0) = 2
    rw [puncturedTorus_edgeSet_zero]
    exact geometricIntersection_puncturedTorus_negSq_meridian_arc
  · show geometricIntersection _ (puncturedTorus.edgeSet 1) = 1
    rw [puncturedTorus_edgeSet_one]
    exact geometricIntersection_puncturedTorus_negSq_longitude_arc
  · show geometricIntersection _ (puncturedTorus.edgeSet 2) = 1
    rw [puncturedTorus_edgeSet_two]
    exact geometricIntersection_puncturedTorus_negSq_diagonal_arc

/-- The diagram of the preceding test is a simple diagram of the punctured torus. -/
theorem isMulticurve_puncturedTorus_negSq' :
    IsMulticurve {x : Surface.puncturedTorus |
      (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} :=
  isMulticurve_puncturedTorus_negSq

/-- **The coordinates tell diagrams apart.**  The simple diagrams `Circle × {-1}` and the graph
of `z ↦ -z ^ 2` have different edge coordinates, `(0, 1, 1)` and `(2, 1, 1)`, and so no isotopy
of the once-punctured torus with compact support carries one onto the other. -/
theorem not_isotopic_puncturedTorus_neg_meridian_negSq :
    ¬ IsotopicWithCompactSupport
      {x : Surface.puncturedTorus | (x : Circle × Circle).2 = -1}
      {x : Surface.puncturedTorus |
        (x : Circle × Circle).2 = -(x : Circle × Circle).1 ^ 2} := by
  refine not_isotopic_of_edgeCoordinates_ne puncturedTorus fun h => ?_
  have h0 := congrFun h 0
  rw [edgeCoordinates_puncturedTorus_neg_meridian, edgeCoordinates_puncturedTorus_negSq] at h0
  exact absurd h0 (by decide)

/-- **Not the number of common points.**  The graph of `z ↦ exp (Re z)`, a simple diagram of the
once-punctured torus, has the coordinate `0` at the edge `0`, the arc of the meridian: an
isotopy with compact support moves it off this arc. -/
theorem edgeCoordinates_puncturedTorus_graph_zero :
    puncturedTorus.edgeCoordinates
      {x : Surface.puncturedTorus |
        (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} 0 = 0 := by
  show geometricIntersection _ (puncturedTorus.edgeSet 0) = 0
  rw [puncturedTorus_edgeSet_zero, geometricIntersection_comm]
  exact geometricIntersection_puncturedTorus_meridian_arc_graph

/-- The graph of the preceding test has a point on the edge `0`, the point `(i, 1)`: its
coordinate there is less than the number of its points on the edge. -/
theorem nonempty_puncturedTorus_graph_inter_edgeSet_zero :
    ({x : Surface.puncturedTorus |
        (x : Circle × Circle).2 = Circle.exp ((x : Circle × Circle).1 : ℂ).re} ∩
      puncturedTorus.edgeSet 0).Nonempty := by
  rw [puncturedTorus_edgeSet_zero]
  exact nonempty_puncturedTorus_graph_inter_meridian_arc

end EdgeCoordinatesSanity

end IdealTriangulation

end Surface

end
