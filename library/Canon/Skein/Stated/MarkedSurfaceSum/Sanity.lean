import Canon.Skein.Stated.MarkedSurfaceSum

noncomputable section

open Set unitInterval
open scoped Manifold ContDiff

namespace MarkedSurfaceSumSanity

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [FiniteDimensional ℝ E]
  (o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
  (o' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1))

/-- Over the first summand the sum orientation is `o`. -/
theorem sum_toFun_inl (x : F) (t : Icc (-1 : ℝ) 1) :
    (o.sum o').toFun (Sum.inl x, t) = o.toFun (x, t) := rfl

/-- Over the second summand the sum orientation is `o'` (not `o`, and not the mirror of `o'`). -/
theorem sum_toFun_inr (x : G) (t : Icc (-1 : ℝ) 1) :
    (o.sum o').toFun (Sum.inr x, t) = o'.toFun (x, t) := rfl

/-- The sum orientation is determined by its two restrictions: two orientations of the union that
restrict to `o` and to `o'` have the same value at every point. -/
theorem toFun_eq_sum_toFun (s : ManifoldOrientation (J.prod (𝓡∂ 1)) ((F ⊕ G) × Icc (-1 : ℝ) 1))
    (hl : ∀ x t, s.toFun (Sum.inl x, t) = o.toFun (x, t))
    (hr : ∀ x t, s.toFun (Sum.inr x, t) = o'.toFun (x, t)) (p : (F ⊕ G) × Icc (-1 : ℝ) 1) :
    s.toFun p = (o.sum o').toFun p := by
  obtain ⟨x | x, t⟩ := p
  · exact hl x t
  · exact hr x t

/-- Changing the orientation of the second summand changes the sum there and only there: with the
first summand fixed, the sums of `o` with `o'` and with `o''` agree over the first summand. -/
theorem sum_toFun_inl_congr (o'' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1))
    (x : F) (t : Icc (-1 : ℝ) 1) :
    (o.sum o').toFun (Sum.inl x, t) = (o.sum o'').toFun (Sum.inl x, t) := rfl

section OrientedCharts

variable [IsManifold J ∞ F] [SecondCountableTopology F] [IsManifold J ∞ G]
  [SecondCountableTopology G] [Fact (Module.finrank ℝ E = 2)]

/-- The disjoint union of two positive marked surfaces is positive for the sum orientation: each
edge of a summand runs along the boundary orientation of the union (the product chart of the
summand, carried into the union, is an oriented cube chart of the sum orientation). -/
theorem isPositive_sum (S : ArcMarkedSurface J F) (S'' : ArcMarkedSurface J G)
    (h : S.IsPositive o) (h'' : S''.IsPositive o') : (S.sum S'').IsPositive (o.sum o') := by
  have := S.t2Space
  have := S''.t2Space
  rintro (a | a)
  · obtain ⟨T, hT, hTo, hTc, hTe⟩ := h a
    refine ⟨((⟨Sum.inl, continuous_inl⟩ : C(F, F ⊕ G)).prodMap (ContinuousMap.id _)).comp T,
      (Topology.IsEmbedding.inl.prodMap .id).comp hT, ?_,
      fun p q => ⟨(hTc p q).1, fun h₁ h₂ => congrArg Sum.inl ((hTc p q).2 h₁ h₂)⟩,
      fun t => congrArg Sum.inl (hTe t)⟩
    rw [ContinuousMap.comp_assoc]
    exact ManifoldOrientation.inl_comp_mem_orientedCharts_sum o' hTo
  · obtain ⟨T, hT, hTo, hTc, hTe⟩ := h'' a
    refine ⟨((⟨Sum.inr, continuous_inr⟩ : C(G, F ⊕ G)).prodMap (ContinuousMap.id _)).comp T,
      (Topology.IsEmbedding.inr.prodMap .id).comp hT, ?_,
      fun p q => ⟨(hTc p q).1, fun h₁ h₂ => congrArg Sum.inr ((hTc p q).2 h₁ h₂)⟩,
      fun t => congrArg Sum.inr (hTe t)⟩
    rw [ContinuousMap.comp_assoc]
    exact ManifoldOrientation.inr_comp_mem_orientedCharts_sum o hTo

/-- An oriented cube chart of the second summand is an oriented cube chart of the union whatever
the orientation of the first summand is: the sum orientation over the second summand does not
read the first. -/
theorem inr_comp_mem_orientedCharts_sum_of_any [T2Space F]
    (o₂ : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    {β : C(SkeinCube, G × Icc (-1 : ℝ) 1)} (hβ : β ∈ SkeinCube.orientedCharts o') :
    ((⟨Sum.inr, continuous_inr⟩ : C(G, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β ∈
        SkeinCube.orientedCharts (o.sum o') ∧
      ((⟨Sum.inr, continuous_inr⟩ : C(G, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β ∈
        SkeinCube.orientedCharts (o₂.sum o') :=
  ⟨ManifoldOrientation.inr_comp_mem_orientedCharts_sum o hβ,
    ManifoldOrientation.inr_comp_mem_orientedCharts_sum o₂ hβ⟩

end OrientedCharts

end MarkedSurfaceSumSanity
