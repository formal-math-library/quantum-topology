/-
Tests of the Stiefel vector field of a triangulation.
-/
import Canon.Published2.EulerStructure.StiefelField
import Canon.EulerStructure.Canonical.Sanity
import Canon.Lemmas.Links2.EulerStructure.CarrierDeriv

/-!
# Tests of the Stiefel vector field

* The field of the simplices is the field by which the library compares Euler structures.  It is
  tangent to every face, and its zeros on the standard simplex are the barycentres of the faces.
  On an edge it points towards the midpoint.
* The Stiefel field of a triangulated manifold is the image of the field of the simplices under the
  differential of every closed simplex containing the point, and on a `C¹` triangulation it is the
  only vector field with this property.  Its zeros are the barycentres of the simplices.
* On the circle triangulated by the boundary of a triangle it is `t (1 - t) (1 - 2 t) / 3` times the
  unit field, for the fractional part `t` of three times the angle.  On the 3-sphere triangulated by
  the boundary of the 4-simplex and on a triangulated torus it is continuous.
-/

namespace Published2.EulerStructure

open scoped Manifold
open AbstractSimplicialComplex

section Simplex

variable {ι : Type*} [Fintype ι]

/-- The field of the simplices is the one by which the library compares Euler structures. -/
theorem simplexField_eq_barycentreField (y : ι → ℝ) :
    simplexField y = TriangulationB.barycentreField y :=
  rfl

/-- The field is tangent to the hyperplane of the simplex: its components have sum zero. -/
theorem sum_simplexField (y : ι → ℝ) (hy : ∑ i, y i = 1) : ∑ i, simplexField y i = 0 :=
  TriangulationB.sum_barycentreField y hy

/-- The field is tangent to every face: the component of a vertex vanishes on the opposite face. -/
theorem simplexField_apply_of_eq_zero (y : ι → ℝ) (i : ι) (h : y i = 0) : simplexField y i = 0 :=
  TriangulationB.barycentreField_apply_of_eq_zero y i h

/-- On the standard simplex the field vanishes exactly at the barycentres of the faces. -/
theorem simplexField_eq_zero_iff [DecidableEq ι] (y : ι → ℝ) (hy : y ∈ stdSimplex ℝ ι) :
    simplexField y = 0 ↔ ∃ s : Finset ι, ∀ i, y i = if i ∈ s then (s.card : ℝ)⁻¹ else 0 :=
  TriangulationB.barycentreField_eq_zero_iff y hy

/-- Value.  At a point of an edge that is nearer to the first vertex the field points away from this
vertex, towards the midpoint. -/
theorem simplexField_edge : simplexField ![(2 / 3 : ℝ), 1 / 3] = ![-(2 / 27 : ℝ), 2 / 27] := by
  funext i
  fin_cases i <;> norm_num [simplexField, TriangulationB.barycentreField, Fin.sum_univ_two]

end Simplex

section Field

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [IsManifold I 1 M]

/-- On every closed simplex that contains a point, and not only on the smallest one, the Stiefel
field of a `C¹` triangulation is the image of the field of the simplices under the differential. -/
theorem isCanonicalFieldOn_stiefelField (T : TriangulationB M) :
    T.IsCanonicalFieldOn I (stiefelField I T) Set.univ := by
  intro s hs g hg y hys _ L hL
  have hsy : T.toHomeomorph.symm (T.toHomeomorph y) = y := T.toHomeomorph.symm_apply_apply y
  refine Eq.trans ?_ (mfderivWithin_carrier T hs hg y hys hL
    (v := simplexField (y : Fin T.numVertices → ℝ))
    (simplexField_apply_of_eq_zero _) (sum_simplexField _ hys.1.2))
  unfold stiefelField
  rw [hsy]

/-- On a `C¹` triangulation the Stiefel field is the only vector field that is on every closed
simplex the image of the field of the simplices. -/
theorem eq_stiefelField {T : TriangulationB M} (hT : T.IsOfClass I 1)
    {u : ∀ x : M, TangentSpace I x} (hu : T.IsCanonicalFieldOn I u Set.univ) :
    u = stiefelField I T :=
  funext fun x => TriangulationB.IsCanonicalFieldOn.eq_on hT hu
    (isCanonicalFieldOn_stiefelField T) (Set.mem_univ x)

/-- On a `C¹` triangulation the zeros of the Stiefel field are the barycentres of the simplices. -/
theorem stiefelField_eq_zero_iff {T : TriangulationB M} (hT : T.IsOfClass I 1) (x : M) :
    stiefelField I T x = 0 ↔ ∃ s, T.IsBarycentre s x :=
  TriangulationB.IsCanonicalFieldOn.eq_zero_iff_isBarycentre hT
    (isCanonicalFieldOn_stiefelField T) (Set.mem_univ x)

end Field

section Examples

open Manifold Manifold.FlatTorus

/-- Value.  On the circle `ℝ / ℤ` triangulated by the boundary of a triangle the Stiefel field is
`t (1 - t) (1 - 2 t) / 3` times the unit field in the direction of increasing angles, where `t` is
the fractional part of three times the angle. -/
theorem stiefelField_hollowTriangleCircle (θ : ℝ) :
    stiefelField (𝓡 1) hollowTriangleCircle (angle θ) =
      (Int.fract (3 * θ) * (1 - Int.fract (3 * θ)) * (1 - 2 * Int.fract (3 * θ)) / 3) •
        torusFrame (0 : Fin 1) (angle θ) := by
  obtain ⟨f, hf, hu⟩ := TriangulationB.exists_isCanonicalFieldOn_hollowTriangleCircle
  rw [← hf θ, ← eq_stiefelField TriangulationB.isOfClass_hollowTriangleCircle hu]

/-- Example.  On the 3-sphere triangulated by the boundary of the 4-simplex the Stiefel field is
continuous. -/
theorem continuous_stiefelField_sphere :
    Continuous fun x => (⟨x, stiefelField (𝓡 3) (sphereTriangulation 3) x⟩ :
      TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  obtain ⟨hT, u, hc, hu, -⟩ := TriangulationB.exists_isCanonicalFieldOn_sphereTriangulation
  rwa [← eq_stiefelField hT hu]

/-- Example.  On the torus `ℝ² / ℤ²` triangulated by a grid of squares cut along diagonals the
Stiefel field is continuous. -/
theorem continuous_stiefelField_torus :
    Continuous fun x => (⟨x, stiefelField (𝓡 2) torusGridTriangulation x⟩ :
      TangentBundle (𝓡 2) (FlatTorus 2)) := by
  obtain ⟨hT, u, hc, hu, -⟩ := TriangulationB.exists_isCanonicalFieldOn_torusGridTriangulation
  rwa [← eq_stiefelField hT hu]

end Examples

end Published2.EulerStructure
