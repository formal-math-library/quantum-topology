/-
Tests for properly embedded discs in a piecewise-linear manifold.
-/
import Canon.Manifold3.EssentialDisc
import Canon.Published2.Polyhedra.ProperDisc
import Canon.Published2.Polyhedra.Submanifold.Sanity

/-!
# Tests for piecewise-linear discs

In a vector space these are the piecewise-linear balls of dimension two, with `D ∩ Γ` as boundary.
They are surfaces, and discs in the topological sense. A pyramid is a disc that is properly embedded
in the half-space.
-/

namespace Published2.PolyhedraProperDiscTests

open Set Topology Polyhedra PLBlob
open scoped Manifold

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {I : ModelWithCorners ℝ E H} [HasGroupoid M (PL.plGroupoid I)] {Γ D : Set M}

/-- A properly embedded disc is a surface. -/
theorem isSubmanifold (h : IsProperDisc I Γ D) : IsSubmanifold I 2 D := by
  obtain ⟨g, hg, rfl, -⟩ := h
  exact PolyhedraSubmanifoldTests.isSubmanifold_range I
    (PiecewiseLinear.ChartSanity.isManifold_Icc fun _ => by norm_num [Pi.neg_apply]) hg

/-- In a vector space the properly embedded discs are the piecewise-linear balls of dimension two,
with `D ∩ Γ` as boundary. -/
theorem isProperDisc_iff [FiniteDimensional ℝ W] {Γ D : Set W} :
    IsProperDisc 𝓘(ℝ, W) Γ D ↔ IsBall 2 D (D ∩ Γ) := by
  constructor
  · rintro ⟨g, hg, rfl, hΓ⟩
    obtain ⟨e, he⟩ := PolyhedraSubmanifoldTests.exists_plHomeo hg
    refine ⟨e, ?_⟩
    ext y
    simp only [mem_image, mem_ofPred_eq, he, ← hΓ, mem_inter_iff, mem_range]
    exact ⟨fun ⟨z, hz, h⟩ => h ▸ ⟨⟨z, rfl⟩, hz⟩, fun ⟨⟨z, h⟩, hz⟩ => ⟨z, h ▸ hz, h⟩⟩
  · rintro ⟨e, he⟩
    refine ⟨fun z => e z, PolyhedraEmbeddingTests.isEmbedding_plHomeo e, ?_, fun z => ?_⟩
    · ext y
      exact ⟨fun ⟨z, h⟩ => h ▸ (e z).2, fun hy => ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
    · have h : (e z : W) ∈ D ∩ Γ ↔ (z : Fin 2 → ℝ) ∈ frontier (ball 2) := by
        rw [← he]
        exact ⟨fun ⟨y, hy, h⟩ => EquivLike.injective e (Subtype.ext h) ▸ hy, fun hz => ⟨z, hz, rfl⟩⟩
      exact ⟨fun hz => h.1 ⟨(e z).2, hz⟩, fun hz => (h.2 hz).2⟩

/-- A properly embedded disc is a disc in the topological sense: it is the image of an embedding of
the round disc for which the points sent to `Γ` are those of the circle. -/
theorem exists_isEmbedding_closedBall (h : IsProperDisc I Γ D) :
    ∃ f : Metric.closedBall (0 : ℂ) 1 → M, Topology.IsEmbedding f ∧ range f = D ∧
      ∀ z, f z ∈ Γ ↔ ‖(z : ℂ)‖ = 1 := by
  obtain ⟨g, hg, rfl, hΓ⟩ := h
  -- a homeomorphism from the round disc to the square
  let L : ℂ ≃L[ℝ] (Fin 2 → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hL : (interior (L ⁻¹' ball 2)).Nonempty := by
    refine ⟨0, L.toHomeomorph.preimage_interior (ball 2) ▸ ?_⟩
    rw [PolyhedraBallTests.ball_eq_closedBall, interior_closedBall _ one_ne_zero]
    exact (map_zero L).symm ▸ Metric.mem_ball_self one_pos
  have hc : IsCompact (L ⁻¹' ball 2) :=
    L.toHomeomorph.isClosedEmbedding.isCompact_preimage isCompact_Icc
  have hconv : Convex ℝ (L ⁻¹' ball 2) := (convex_Icc _ _).linear_preimage L.toLinearMap
  obtain ⟨h, -, hcl, hfr⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hL hc.isBounded
  rw [hc.isClosed.closure_eq] at hcl
  replace hfr : h '' (L ⁻¹' frontier (ball 2)) = Metric.sphere 0 1 := by
    rw [← hfr]
    exact congrArg _ (L.toHomeomorph.preimage_frontier (ball 2))
  have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, L (h.symm z) ∈ ball 2 := fun z => by
    obtain ⟨w, hw, hwz⟩ := hcl.ge z.2
    rw [← hwz, h.symm_apply_apply]
    exact hw
  refine ⟨fun z => g ⟨L (h.symm z), hmem z⟩, hg.2.comp (((L.toHomeomorph.isEmbedding.comp
    h.symm.isEmbedding).comp IsEmbedding.subtypeVal).codRestrict _ hmem), ?_, fun z => ?_⟩
  · ext y
    refine ⟨fun ⟨z, hz⟩ => ⟨_, hz⟩, fun ⟨w, hw⟩ => ⟨⟨h (L.symm w), ?_⟩, ?_⟩⟩
    · exact hcl ▸ mem_image_of_mem h (by simp)
    · simpa using hw
  · rw [hΓ, ← mem_sphere_zero_iff_norm, ← hfr]
    refine ⟨fun hz => ⟨_, hz, h.apply_symm_apply _⟩, fun ⟨w, hw, hwz⟩ => ?_⟩
    change L (h.symm z) ∈ frontier (ball 2)
    rw [← hwz, h.symm_apply_apply]
    exact hw

/-- In a 3-manifold with boundary a properly embedded disc is one in the topological sense. -/
theorem isProperDisc_manifold3 (h : IsProperDisc I (TopManifold.boundary 3 M) D) :
    Manifold3.IsProperDisc D := by
  obtain ⟨f, hf, hr, hb⟩ := exists_isEmbedding_closedBall h
  exact ⟨f, hf, hr, ext hb⟩

/-- The pyramid over a square in the boundary of the half-space is a properly embedded disc. -/
theorem isProperDisc_pyramid :
    IsProperDisc (𝓡∂ 3) ((𝓡∂ 3).boundary (EuclideanHalfSpace 3)) (range PL.pyramid) :=
  have : T2Space (EuclideanHalfSpace 3) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 3) // 0 ≤ x 0})
  have h := PL.MapSanity.isPLMap_pyramid_proper
  ⟨PL.pyramid, (PolyhedraEmbeddingTests.isEmbedding_iff_injective _ isCompact_Icc).2 ⟨h.1, h.2.1⟩,
    rfl, h.2.2⟩

/-- The square is properly embedded relative to its boundary curve, but not relative to the whole
plane, which it meets in its interior too, and not relative to the empty set. -/
theorem isProperDisc_square : IsProperDisc 𝓘(ℝ, Fin 2 → ℝ) (frontier (ball 2)) (ball 2) ∧
    ¬ IsProperDisc 𝓘(ℝ, Fin 2 → ℝ) univ (ball 2) ∧
    ¬ IsProperDisc 𝓘(ℝ, Fin 2 → ℝ) ∅ (ball 2) := by
  refine ⟨⟨Subtype.val, PolyhedraEmbeddingTests.isEmbedding_plHomeo (PLHomeo.refl _),
    Subtype.range_coe, fun z => Iff.rfl⟩, ?_, ?_⟩
  · rintro ⟨g, -, -, h⟩
    obtain ⟨-, i, hi⟩ := PolyhedraBallTests.mem_sphere_iff.1
      ((h ⟨0, PolyhedraBallTests.mem_ball_iff.2 (by simp)⟩).1 (mem_univ _))
    simp at hi
  · rintro ⟨g, -, -, h⟩
    exact (h ⟨1, PolyhedraBallTests.mem_ball_iff.2 (by simp)⟩).2
      (PolyhedraBallTests.mem_sphere_iff.2 (by simp))

end Published2.PolyhedraProperDiscTests
