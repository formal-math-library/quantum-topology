import Canon.Topology.PiecewiseLinear.SingularThreeManifold
import Canon.Lemmas.SimplicialComplex.SingularManifold
import Canon.Lemmas.SimplicialComplex.OnFinsuppLink
import Canon.Lemmas.SimplicialComplex.Points

/-!
# Tests for singular 3-manifolds among geometric complexes

* Link with the abstract notion: a geometric complex is a singular 3-manifold exactly when the
  abstract complex of its faces is a singular manifold
  (`PreAbstractSimplicialComplex.IsSingularManifold`), and the standard realisation of an
  abstract singular manifold is a singular 3-manifold.
* Examples: the boundary of the standard 4-simplex, a triangulated 3-sphere; a finite set of
  points; a single point is not a combinatorial 3-manifold.
* Non-examples: the standard 3-simplex (a triangle lies in one tetrahedron only), the boundary
  of the standard 3-simplex (a 2-sphere: it has edges and no tetrahedron), the boundary of the
  standard 5-simplex (a 4-sphere: it has simplices of dimension four), the points of the real
  line (infinitely many faces).
* Properties: every triangle is a face of exactly two tetrahedra, every edge is a face of at
  least three triangles, and the link of a vertex is a closed surface.
-/

namespace Geometry.SimplicialComplex.SingularThreeManifoldSanity

open PreAbstractSimplicialComplex

section general

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- A geometric complex is a singular 3-manifold exactly when the abstract complex of its faces
is a singular manifold. -/
theorem isSingularThreeManifold_iff (K : SimplicialComplex ℝ E) :
    K.IsSingularThreeManifold ↔ K.toPreAbstractSimplicialComplex.IsSingularManifold := by
  unfold IsSingularThreeManifold PreAbstractSimplicialComplex.IsSingularManifold
  simp only [toPreAbstractSimplicialComplex_link_eq]

/-- In a singular 3-manifold every triangle is a face of exactly two tetrahedra. -/
theorem ncard_tetrahedra_of_isSingularThreeManifold {K : SimplicialComplex ℝ E}
    (h : K.IsSingularThreeManifold) {s : Finset E} (hs : s ∈ K.faces) (h3 : s.card = 3) :
    {t | t ∈ K.faces ∧ s ⊆ t ∧ t.card = 4}.ncard = 2 :=
  ((isSingularThreeManifold_iff K).1 h).ncard_tetrahedra hs h3

/-- In a singular 3-manifold every edge is a face of at least three triangles: three distinct
points span a face together with the edge. -/
theorem exists_three_triangles_of_isSingularThreeManifold {K : SimplicialComplex ℝ E}
    (h : K.IsSingularThreeManifold) {s : Finset E} (hs : s ∈ K.faces) (h2 : s.card = 2) :
    ∃ x y z : E, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ (x ∉ s ∧ insert x s ∈ K.faces) ∧
      (y ∉ s ∧ insert y s ∈ K.faces) ∧ (z ∉ s ∧ insert z s ∈ K.faces) :=
  ((isSingularThreeManifold_iff K).1 h).exists_three_triangles hs h2

/-- In a singular 3-manifold the link of a vertex `v` is a closed surface: in it, the link of
every vertex is a circle and the link of every edge is a pair of points. -/
theorem link_link_of_isSingularThreeManifold {K : SimplicialComplex ℝ E}
    (h : K.IsSingularThreeManifold) {v : E} {e : Finset E} (he : e ∈ (K.link {v}).faces) :
    (e.card = 1 → ((K.link {v}).link e).toPreAbstractSimplicialComplex.IsCircle) ∧
      (e.card = 2 → ((K.link {v}).link e).toPreAbstractSimplicialComplex.IsTwoPoints) := by
  have he' : e ∈ (K.toPreAbstractSimplicialComplex.link {v}).faces := by
    rw [← toPreAbstractSimplicialComplex_link_eq]
    exact he
  have key := ((isSingularThreeManifold_iff K).1 h).link_vertex he'
  rwa [← toPreAbstractSimplicialComplex_link_eq, ← toPreAbstractSimplicialComplex_link_eq] at key

/-- A finite set of points is a singular 3-manifold: it has no edges and no triangles, and
nothing is asked of the links of vertices. -/
theorem isSingularThreeManifold_ofPoints {S : Set E} (hS : S.Finite) :
    (ofPoints S).IsSingularThreeManifold := by
  refine ⟨(finite_faces_ofPoints_iff S).2 hS, ?_, ?_, ?_⟩
  · rintro _ ⟨x, -, rfl⟩
    simp
  · rintro _ ⟨x, -, rfl⟩ h2
    simp at h2
  · rintro _ ⟨x, -, rfl⟩ h3
    simp at h3

/-- A single point is a singular 3-manifold and not a combinatorial 3-manifold: its link has no
faces, and is not a 2-sphere. -/
theorem isSingularThreeManifold_and_not_isCombinatorialManifold_ofPoints (x : E) :
    (ofPoints {x}).IsSingularThreeManifold ∧ ¬ (ofPoints {x}).IsCombinatorialManifold 3 := by
  refine ⟨isSingularThreeManifold_ofPoints (Set.finite_singleton x), fun h => ?_⟩
  obtain ⟨e⟩ := h.2 x (mem_vertices.2 ⟨x, rfl, rfl⟩)
  have hy : Finsupp.single (0 : Fin 4) (1 : ℝ) ∈ (stdSimplexBoundary 3).space := by
    refine mem_space_iff.2 ⟨{Finsupp.single 0 1}, ?_, subset_convexHull ℝ _ (by simp)⟩
    have h0 := (stdSimplexBoundary.image_single_mem_faces_iff 3 {0}).2 ⟨by decide, by decide⟩
    rwa [Finset.image_singleton] at h0
  obtain ⟨s, ⟨⟨z, hz, rfl⟩, hd, -⟩, -⟩ := mem_space_iff.1 (e.toEquiv.symm ⟨_, hy⟩).2
  rw [Set.mem_singleton_iff] at hz
  rw [hz] at hd
  exact Finset.disjoint_singleton_left.1 hd (Finset.mem_singleton_self x)

end general

/-- The complex of the points of the real line has no edges and is not a singular 3-manifold:
it has infinitely many faces. -/
theorem not_isSingularThreeManifold_ofPoints_univ :
    ¬ (ofPoints (Set.univ : Set ℝ)).IsSingularThreeManifold := fun h =>
  Set.infinite_univ ((finite_faces_ofPoints_iff _).1 h.1)

section standard

variable {ι : Type*} [DecidableEq ι]

/-- The standard realisation of an abstract singular manifold is a singular 3-manifold. -/
theorem isSingularThreeManifold_onFinsupp {P : PreAbstractSimplicialComplex ι}
    (h : P.IsSingularManifold) : (onFinsupp (𝕜 := ℝ) P).IsSingularThreeManifold :=
  (isSingularThreeManifold_iff _).2 (h.map single_one_injective)

/-- The boundary of the standard 4-simplex, a triangulated 3-sphere, is a singular
3-manifold. -/
theorem isSingularThreeManifold_stdSimplexBoundary :
    (stdSimplexBoundary 4).IsSingularThreeManifold := by
  have h : properFaces 4 = skeleton (Fin 5) 3 := by
    ext s
    change s.Nonempty ∧ s ≠ Finset.univ ↔ s.Nonempty ∧ s.card ≤ 3 + 1
    refine and_congr_right fun _ => ?_
    rw [← Finset.card_lt_iff_ne_univ, Fintype.card_fin]
    omega
  exact isSingularThreeManifold_onFinsupp (P := properFaces 4)
    (h ▸ isSingularManifold_skeleton (Fintype.card_fin 5))

/-- The standard 3-simplex, a tetrahedron with all its faces, is not a singular 3-manifold: a
triangle lies in one tetrahedron only. -/
theorem not_isSingularThreeManifold_stdSimplex : ¬ (stdSimplex 3).IsSingularThreeManifold := by
  intro h
  have hs : (({0, 1, 2} : Finset (Fin 4)).image fun i => Finsupp.single i (1 : ℝ)) ∈
      (stdSimplex 3).faces :=
    (image_single_mem_faces_onFinsupp _ _).2 (by decide : ({0, 1, 2} : Finset (Fin 4)).Nonempty)
  have key := ncard_tetrahedra_of_isSingularThreeManifold h hs
    (by rw [Finset.card_image_of_injective _ single_one_injective]; rfl)
  have hsub : {t | t ∈ (stdSimplex 3).faces ∧
      (({0, 1, 2} : Finset (Fin 4)).image fun i => Finsupp.single i (1 : ℝ)) ⊆ t ∧ t.card = 4} ⊆
      {Finset.univ.image fun i : Fin 4 => Finsupp.single i (1 : ℝ)} := by
    rintro t ⟨ht, -, h4⟩
    obtain ⟨u, -, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    rw [Finset.card_image_of_injective _ single_one_injective] at h4
    rw [Finset.eq_univ_of_card u (by rw [h4, Fintype.card_fin])]
    exact Set.mem_singleton _
  have hle := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [key, Set.ncard_singleton] at hle
  omega

/-- The boundary of the standard 3-simplex, a triangulated 2-sphere, is not a singular
3-manifold: it has an edge and no tetrahedron, so the link of the edge is no circle. -/
theorem not_isSingularThreeManifold_stdSimplexBoundary_three :
    ¬ (stdSimplexBoundary 3).IsSingularThreeManifold := fun h =>
  not_isSingularManifold_of_card_le_three
    ⟨_, (stdSimplexBoundary.image_single_mem_faces_iff 3 {0, 1}).2 ⟨by decide, by decide⟩,
      by rw [Finset.card_image_of_injective _ single_one_injective]; rfl⟩
    (fun _ hs => stdSimplexBoundary.card_le_of_mem_faces hs) ((isSingularThreeManifold_iff _).1 h)

/-- The boundary of the standard 5-simplex, a triangulated 4-sphere, is not a singular
3-manifold: it has simplices of dimension four. -/
theorem not_isSingularThreeManifold_stdSimplexBoundary_five :
    ¬ (stdSimplexBoundary 5).IsSingularThreeManifold := fun h => by
  have h5 := h.2.1 _
    ((stdSimplexBoundary.image_single_mem_faces_iff 5 {0, 1, 2, 3, 4}).2 ⟨by decide, by decide⟩)
  rw [Finset.card_image_of_injective _ single_one_injective] at h5
  exact absurd h5 (by decide)

end standard

end Geometry.SimplicialComplex.SingularThreeManifoldSanity
