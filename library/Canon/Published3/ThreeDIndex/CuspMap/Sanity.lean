import Canon.Published3.ThreeDIndex.CuspMap
import Canon.Lemmas.Links3.ThreeDIndex.CuspMap
import Canon.ThreeDIndex.CuspTriangulation.Sanity

/-!
# Tests for the cusp triangulation as a combinatorial map

The examples are the triangulation of the figure-eight knot complement, whose cusp is a torus, and
the double of a tetrahedron, which has four spherical cusps.

* All faces are triangles, the sides of a truncation triangle follow each other in the positive
  sense, and the components of the surface are the cusps.
* The surface is a union of tori exactly when the triangulation has torus cusps.
* The normal multicurves on the map are those of the library on the truncation triangles.
* Every edge of the triangulation ends at exactly two vertices of the cusp triangulation.
-/

namespace Published3.GluedTetrahedra.CuspMapTest

open TuraevViro TuraevViro.GluedTetrahedra IdealExamples IndexExamples Equiv
open TuraevViro.GluedTetrahedra.CuspTriangulationSanity

variable {M : Type*} [TopologicalSpace M] {T : TuraevViro.GluedTetrahedra M}

/-! ### The surface -/

/-- All faces are triangles. -/
theorem isTrivalent_dual (hT : T.IsOrientedIdeal) : (cuspMap hT).dual.IsTrivalent :=
  isTrivalent_dual_cuspMap hT

/-- After the side from the corner on `{a, b}` to the corner on `{a, d}` comes the side from there
to the corner on `{a, c}`, for an even ordering `(a, b, c, d)`. -/
theorem dual_rot_figureEight (h : figureEight.IsOrientedIdeal)
    (x : Bool × alternatingGroup (Fin 4)) :
    ((cuspMap h).dual.rot x).1 = x.1 ∧
      ⇑((cuspMap h).dual.rot x).2.1 = ![x.2.1 0, x.2.1 3, x.2.1 1, x.2.1 2] := by
  rw [dual_rot_cuspMap]
  refine ⟨rfl, funext fun i => ?_⟩
  fin_cases i
  exacts [congrArg x.2.1 (by decide), congrArg x.2.1 (by decide), congrArg x.2.1 (by decide),
    congrArg x.2.1 (by decide)]

/-- The components of the surface are the cusps. -/
theorem component_eq_iff (hT : T.IsOrientedIdeal) (x y : T.Tet × alternatingGroup (Fin 4)) :
    (cuspMap hT).component x = (cuspMap hT).component y ↔
      T.cuspAt x.1 (x.2.1 0) = T.cuspAt y.1 (y.2.1 0) :=
  component_cuspMap_eq_iff hT x y

/-- Torus cusps in the sense of the library. -/
theorem isTorusCusped_iff_isUnionOfTori :
    T.IsTorusCusped ↔ ∃ hT : T.IsOrientedIdeal, CombinatorialMap.IsUnionOfTori (cuspMap hT) :=
  isTorusCusped_iff

/-- The cusp of the figure-eight knot complement is a torus. -/
theorem isUnionOfTori_figureEight (h : figureEight.IsOrientedIdeal) :
    CombinatorialMap.IsUnionOfTori (cuspMap h) :=
  (isTorusCusped_iff.1 isTorusCusped_figureEight).2

/-- The cusps of the double of a tetrahedron are not tori. -/
theorem not_isUnionOfTori_orientedDouble (h : orientedDouble.IsOrientedIdeal) :
    ¬CombinatorialMap.IsUnionOfTori (cuspMap h) := fun h' =>
  not_isTorusCusped_orientedDouble.2 (isTorusCusped_iff.2 ⟨h, h'⟩)

/-- The normal multicurves on the map are the ones that the library defines on the truncation
triangles, with the same arcs at every corner. -/
theorem exists_normalMulticurveEquiv (hT : T.IsOrientedIdeal) :
    ∃ e : CombinatorialMap.NormalMulticurve (cuspMap hT) ≃ T.NormalMulticurve,
      ∀ γ x, (e γ).arcs x.1 (x.2.1 0) (x.2.1 1) = γ.arcs x :=
  ⟨normalMulticurveEquiv hT, fun γ x => cornerArcs_apply γ.arcs x⟩

/-! ### The edge at a vertex -/

/-- Every edge of the triangulation has two ends. -/
theorem ncard_ends (hT : T.IsOrientedIdeal) (e : T.Edge) :
    {v : T.CuspVertex | cuspVertexEdge v = e}.ncard = 2 :=
  ncard_cuspVertexEdge hT e

/-- In the double of a tetrahedron the vertex at the end `a` of the edge `{a, c}` belongs to this
edge. -/
theorem cuspVertexEdge_orientedDouble (a c : Fin 4) (h : a ≠ c) :
    doubleEdgeEquiv (cuspVertexEdge (orientedDouble.vertexAt ⟨(false, a, c), h⟩)) =
      ⟨{a, c}, Finset.card_pair h⟩ :=
  rfl

end Published3.GluedTetrahedra.CuspMapTest
