import Canon.Published2.Triangulation.Carrier
import Canon.Published2.GeometricComplex.Barycentric
import Canon.Lemmas.SimplicialComplex.Barycentric
import Canon.Lemmas.Triangulation.SimplexBoundary
import Canon.Triangulation.TwistedBoundary

/-!
# Tests of the barycentric coordinates on a triangulated space

The coordinates of a point are non-negative and have sum one, they depend continuously on the point
and determine it, and they are the barycentric coordinates of a point of a geometric complex. The
carrier of a point is the least simplex that contains it.
-/

namespace Published2.TriangulationCarrierTests

open Triangulation AbstractSimplicialComplex

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X) (x y : X)

/-- The coordinates are those of a point of the polyhedron. -/
theorem barycentricCoord_mem : barycentricCoord T x ∈ T.complex.stdRealization :=
  (T.toHomeomorph.symm x).2

/-- The coordinates are non-negative and have sum one. -/
theorem barycentricCoord_nonneg_sum :
    (∀ v, 0 ≤ barycentricCoord T x v) ∧ ∑ v, barycentricCoord T x v = 1 :=
  T.complex.realization_subset_stdSimplex (barycentricCoord_mem T x)

/-- The coordinates determine the point. -/
theorem barycentricCoord_injective : Function.Injective (barycentricCoord T) :=
  Subtype.val_injective.comp T.toHomeomorph.symm.injective

/-- The coordinates are continuous. -/
theorem continuous_barycentricCoord : Continuous (barycentricCoord T) :=
  continuous_subtype_val.comp T.toHomeomorph.symm.continuous

/-- The vertex `v` has the coordinate one with respect to `v` and zero with respect to the other
vertices. -/
theorem barycentricCoord_vertex (v w : Fin T.numVertices) :
    barycentricCoord T (T.vertex v) w = if w = v then 1 else 0 := by
  rw [barycentricCoord, TriangulationB.vertex, Homeomorph.symm_apply_apply]
  exact T.complex.vertex_apply v w

/-- The carrier of a vertex is the vertex. -/
theorem carrier_vertex (v : Fin T.numVertices) : carrier T (T.vertex v) = {v} := by
  ext w
  simp [carrier, barycentricCoord_vertex]

/-- The carrier is a simplex. -/
theorem carrier_mem : carrier T x ∈ T.faces := by
  obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 (barycentricCoord_mem T x)
  refine T.down_closed s hs _ (fun v hv => ?_) ?_
  · exact mem_of_mem_closedFace_of_ne_zero hxs (Finset.mem_filter.1 hv).2
  · rw [Finset.nonempty_iff_ne_empty]
    intro h
    have h0 : ∀ v, barycentricCoord T x v = 0 := fun v => by_contra fun hv =>
      Finset.notMem_empty v (h ▸ Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩)
    have h1 := (barycentricCoord_nonneg_sum T x).2
    simp [h0] at h1

/-- A point lies in a closed simplex exactly when its carrier is a face of the simplex. -/
theorem mem_simplex_iff (s : Finset (Fin T.numVertices)) :
    x ∈ T.simplex s ↔ carrier T x ⊆ s := by
  constructor
  · rintro ⟨p, hp, rfl⟩ v hv
    refine mem_of_mem_closedFace_of_ne_zero hp ?_
    simpa [carrier, barycentricCoord] using hv
  · refine fun h => ⟨T.toHomeomorph.symm x, ⟨(barycentricCoord_nonneg_sum T x), fun v hv => ?_⟩,
      T.toHomeomorph.apply_symm_apply x⟩
    by_contra h0
    exact hv (h (Finset.mem_filter.2 ⟨Finset.mem_univ v, h0⟩))

/-- The carrier is the least simplex that contains the point. -/
theorem isLeast_carrier : IsLeast {s ∈ T.faces | x ∈ T.simplex s} (carrier T x) :=
  ⟨⟨carrier_mem T x, (mem_simplex_iff T x _).2 subset_rfl⟩, fun _ hs =>
    (mem_simplex_iff T x _).1 hs.2⟩

/-- In the standard realisation, whose vertices are the basis vectors, these coordinates are the
barycentric coordinates of a point of a geometric complex. -/
theorem isBarycentric_onFinsupp :
    GeometricComplex.IsBarycentric
      (Geometry.SimplicialComplex.onFinsupp (𝕜 := ℝ) T.complex.toPreAbstractSimplicialComplex)
      (Finsupp.equivFunOnFinite.symm (barycentricCoord T x))
      ((Finsupp.equivFunOnFinite.symm (barycentricCoord T x)).mapDomain
        fun v => Finsupp.single v 1) := by
  classical
  set f := Finsupp.equivFunOnFinite.symm (barycentricCoord T x)
  set j : Fin T.numVertices → Fin T.numVertices →₀ ℝ := fun v => Finsupp.single v 1
  have hj : Function.Injective j := Finsupp.single_left_injective one_ne_zero
  have hsupp : (f.mapDomain j).support = f.support.image j :=
    Finsupp.mapDomain_support_of_injective hj f
  refine ⟨?_, fun u => ?_, ?_, ?_⟩
  · rw [hsupp]
    refine (Geometry.SimplicialComplex.image_single_mem_faces_onFinsupp _ _).2 ?_
    convert carrier_mem T x
    ext v
    simp [f, carrier]
  · by_cases hu : u ∈ Set.range j
    · obtain ⟨v, rfl⟩ := hu
      rw [Finsupp.mapDomain_apply hj]
      exact (barycentricCoord_nonneg_sum T x).1 v
    · rw [Finsupp.mapDomain_of_notMem_range _ _ hu]
  · rw [hsupp, Finset.sum_image hj.injOn]
    simp_rw [Finsupp.mapDomain_apply hj]
    rw [← (barycentricCoord_nonneg_sum T x).2]
    exact Finset.sum_subset (Finset.subset_univ _) fun v _ hv => Finsupp.notMem_support_iff.1 hv
  · rw [hsupp, Finset.sum_image hj.injOn]
    simp_rw [Finsupp.mapDomain_apply hj, j, Finsupp.smul_single, smul_eq_mul, mul_one]
    exact f.sum_single

/-- The vertices of the carrier are those with a nonzero coordinate. -/
theorem mem_carrier (v : Fin T.numVertices) : v ∈ carrier T x ↔ barycentricCoord T x v ≠ 0 := by
  simp [carrier]

/-- On the boundary of a triangle, the midpoint of an edge has the coordinates `1/2` with respect to
the ends of the edge, which form its carrier. -/
theorem midpoint_simplexBoundary : ∀ p : (simplexBoundaryB 1).stdRealization,
    (p : Fin 3 → ℝ) = ![1 / 2, 1 / 2, 0] →
      barycentricCoord (TriangulationB.simplexBoundaryB 1) p (1 : Fin 3) = 1 / 2 ∧
        ∀ v : Fin 3, v ∈ carrier (TriangulationB.simplexBoundaryB 1) p ↔ v ≠ 2 := by
  intro p hp
  have h : ∀ v : Fin 3, barycentricCoord (TriangulationB.simplexBoundaryB 1) p v =
      (![1 / 2, 1 / 2, 0] : Fin 3 → ℝ) v := fun v => congrFun hp v
  refine ⟨h 1, fun v => (mem_carrier (TriangulationB.simplexBoundaryB 1) p v).trans ?_⟩
  refine (not_congr (Eq.congr_left (h v))).trans ?_
  fin_cases v <;> simp

end Published2.TriangulationCarrierTests
