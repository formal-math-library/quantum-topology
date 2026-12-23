import Canon.Lemmas.Manifold.SphereTriangulation
import Canon.Published2.Triangulation.SphereOfSimplex
import Mathlib.Analysis.Normed.Affine.Convex

/-!
# Tests for the triangulation of the sphere by the boundary of a simplex

A point of the boundary and its image lie on one ray from the origin, and the simplices of the
triangulation are the intersections of the sphere with the cones over the faces of the simplex.
In a space of dimension one the sphere consists of the two points `-1` and `1`. In every positive
dimension there is a simplex around the origin, and the simplex with the vertices
`-(e₀ + ⋯ + eₙ), e₀, …, eₙ` gives the triangulation that the library uses for its fundamental cycle
of the sphere.
-/

namespace Published2.Triangulation.SphereOfSimplexSanity

open AbstractSimplicialComplex

section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (b : AffineBasis (Fin (n + 2)) ℝ E) (h : (0 : E) ∈ interior (convexHull ℝ (Set.range b)))

/-- A point of the boundary and its image on the sphere lie on one ray from the origin. -/
theorem exists_smul_eq (y : (simplexBoundaryB n).stdRealization) :
    ∃ t : ℝ, 0 < t ∧ t • ((sphereOfSimplex b h).toHomeomorph y : E) = ∑ i, y.1 i • b i := by
  have h0 : ‖∑ i, y.1 i • b i‖ ≠ 0 := fun h0 => by
    have h1 : ‖((sphereOfSimplex b h).toHomeomorph y : E)‖ = 1 := by simp
    have h2 : ((sphereOfSimplex b h).toHomeomorph y : E) =
      ‖∑ i, y.1 i • b i‖⁻¹ • ∑ i, y.1 i • b i := rfl
    rw [h2, h0] at h1
    simp at h1
  exact ⟨_, (norm_nonneg _).lt_of_ne' h0, smul_inv_smul₀ h0 _⟩

/-- The closed simplex with the vertex set `s` is the intersection of the sphere with the cone over
the face with the vertices `b i`, `i ∈ s`. -/
theorem simplex_eq {s : Finset (Fin (n + 2))} (hs : s ≠ Finset.univ) :
    (sphereOfSimplex b h).simplex s =
      {u : Metric.sphere (0 : E) 1 | ∃ t : ℝ, 0 < t ∧ t • (u : E) ∈ convexHull ℝ (b '' s)} := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨t, ht, e⟩ := exists_smul_eq b h y
    refine ⟨t, ht, ?_⟩
    have hs : ∑ i ∈ s, y.1 i = ∑ i, y.1 i :=
      Finset.sum_subset (Finset.subset_univ s) fun i _ hi => hy.2 i hi
    rw [e, ← Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hy.2 i hi, zero_smul]]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hy.1.1 i) (hs.trans hy.1.2)
      fun i hi => subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  · rintro ⟨t, ht, hu⟩
    have hc : convexHull ℝ (b '' s) ⊆
        ⋂ i, (b.coord i ⁻¹' Set.Ici 0 ∩ ⋂ _ : i ∉ s, b.coord i ⁻¹' {0}) := by
      refine convexHull_min ?_ (convex_iInter fun i => ((convex_Ici 0).affine_preimage _).inter
        (convex_iInter fun _ => (convex_singleton 0).affine_preimage _))
      rintro _ ⟨j, hj, rfl⟩
      simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
        Set.mem_singleton_iff, b.coord_apply]
      exact fun i => ⟨by split_ifs <;> simp, fun hi => if_neg fun hij : i = j => hi (hij ▸ hj)⟩
    have hu' := Set.mem_iInter.1 (hc hu)
    have hy : (fun i => b.coord i (t • (u : E))) ∈ closedFace s :=
      ⟨⟨fun i => (hu' i).1, b.sum_coord_apply_eq_one _⟩, fun i hi => Set.mem_iInter.1 (hu' i).2 hi⟩
    have hs' : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty.1 hne] at hu
      simp at hu
    refine ⟨⟨_, Set.mem_iUnion₂.2 ⟨s, ⟨hs', hs⟩, hy⟩⟩, hy, Subtype.ext ?_⟩
    obtain ⟨r, hr, e⟩ := exists_smul_eq b h ⟨_, Set.mem_iUnion₂.2 ⟨s, ⟨hs', hs⟩, hy⟩⟩
    have e' := e.trans (b.linear_combination_coord_eq_self (t • (u : E)))
    have hrt := congrArg norm e'
    rw [norm_smul, norm_smul, norm_eq_of_mem_sphere, norm_eq_of_mem_sphere, mul_one, mul_one,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg ht.le] at hrt
    rw [hrt] at e'
    exact smul_right_injective E ht.ne' e'

end

/-- In every normed space of dimension `n + 1` there is a simplex around the origin. -/
theorem exists_affineBasis (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n + 1) :
    ∃ b : AffineBasis (Fin (n + 2)) ℝ E, (0 : E) ∈ interior (convexHull ℝ (Set.range b)) := by
  have h := exists_mem_interior_convexHull_affineBasis (Filter.univ_mem (f := nhds (0 : E)))
  rw [hE] at h
  exact h.imp fun _ hb => hb.1

/-- The segment from `-1` to `1`, as a simplex of the real line around the origin. -/
noncomputable def segment : AffineBasis (Fin 2) ℝ ℝ where
  toFun := ![-1, 1]
  ind' := affineIndependent_of_ne ℝ (by norm_num)
  tot' := by
    refine (AffineIndependent.affineSpan_eq_top_iff_card_eq_finrank_add_one
      (affineIndependent_of_ne ℝ (by norm_num))).2 ?_
    simp

theorem zero_mem : (0 : ℝ) ∈ interior (convexHull ℝ (Set.range segment)) := by
  have h : Set.range segment = {-1, 1} := Matrix.range_cons_cons_empty _ _ _
  rw [h, convexHull_pair, segment_eq_Icc (by norm_num), interior_Icc]
  norm_num

/-- The end points of the segment triangulate the sphere `{-1, 1}` of the real line. -/
theorem simplex_segment :
    (sphereOfSimplex segment zero_mem).simplex ({0} : Finset (Fin 2)) = {⟨-1, by simp⟩} := by
  rw [simplex_eq _ _ (by decide)]
  ext ⟨u, hu⟩
  have h : segment 0 = -1 := rfl
  simp only [Finset.coe_singleton, Set.image_singleton, h, convexHull_singleton,
    Set.mem_singleton_iff, Set.mem_ofPred_eq, smul_eq_mul, Subtype.mk.injEq]
  constructor
  · rintro ⟨t, ht, e⟩
    have : |u| = 1 := by simpa using hu
    rcases eq_or_eq_neg_of_abs_eq this with rfl | rfl
    · linarith
    · rfl
  · rintro rfl
    exact ⟨1, one_pos, by norm_num⟩

/-- The triangulation that the library uses for its fundamental cycle of the sphere is the one given
by the simplex with the vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ`. -/
theorem eq_sphereTriangulation (n : ℕ)
    (b : AffineBasis (Fin (n + 2)) ℝ (EuclideanSpace ℝ (Fin (n + 1))))
    (h : 0 ∈ interior (convexHull ℝ (Set.range b))) (hb : ⇑b = Manifold.simplexVertex n) :
    sphereOfSimplex b h = Manifold.sphereTriangulation n := by
  refine congrArg (TriangulationB.ofHomeomorph (simplexBoundaryB n)) (Homeomorph.ext fun y => ?_)
  refine Subtype.ext (Eq.trans ?_ (Manifold.coe_simplexBoundaryHomeomorphSphere n y).symm)
  rw [← hb]
  rfl

end Published2.Triangulation.SphereOfSimplexSanity
