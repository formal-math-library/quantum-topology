import Canon.Skein.Stated.MarkedSurface


noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace ManifoldOrientation

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']

theorem mfderiv_extChartAt_of_embedding (φ : M → M') (hφ : IsOpenEmbedding φ)
    (h1 : ∀ x y : M, chartAt H (φ x) (φ y) = chartAt H x y)
    (h2 : ∀ (x : M) (z : H), (chartAt H (φ x)).symm z = φ ((chartAt H x).symm z))
    (x y : M) :
    (mfderiv I 𝓘(ℝ, E) (extChartAt I (φ x)) (φ y) : E →L[ℝ] E) =
      mfderiv I 𝓘(ℝ, E) (extChartAt I x) y := by
  have hw : writtenInExtChartAt I 𝓘(ℝ, E) (φ y) (extChartAt I (φ x)) =
      writtenInExtChartAt I 𝓘(ℝ, E) y (extChartAt I x) := by
    ext z
    simp [writtenInExtChartAt, extChartAt, h1, h2]
  have hp : extChartAt I (φ y) (φ y) = extChartAt I y y := by
    simp [extChartAt, h1]
  have hc : ContinuousAt (extChartAt I (φ x)) (φ y) ↔ ContinuousAt (extChartAt I x) y := by
    rw [← hφ.continuousAt_iff]
    have : (extChartAt I (φ x)) ∘ φ = extChartAt I x := by
      ext z; simp [extChartAt, h1]
    rw [this]
  have hd : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I (φ x)) (φ y) ↔
      MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) y := by
    rw [mdifferentiableAt_iff, mdifferentiableAt_iff, hw, hp, hc]
  by_cases h : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I x) y
  · rw [h.mfderiv, (hd.mpr h).mfderiv, hw, hp]
  · rw [mfderiv_zero_of_not_mdifferentiableAt h, mfderiv_zero_of_not_mdifferentiableAt (mt hd.mp h)]
    rfl

end general

section sum

variable {H F G K N : Type*} [TopologicalSpace H] [TopologicalSpace F] [ChartedSpace H F]
  [TopologicalSpace G] [ChartedSpace H G] [TopologicalSpace K] [TopologicalSpace N]
  [ChartedSpace K N]

theorem sum_chartAt_inl_symm_apply (a : F) (z : H) :
    (chartAt H (Sum.inl a : F ⊕ G)).symm z = Sum.inl ((chartAt H a).symm z) := by
  rw [ChartedSpace.sum_chartAt_inl]
  rfl

theorem sum_chartAt_inr_symm_apply (a : G) (z : H) :
    (chartAt H (Sum.inr a : F ⊕ G)).symm z = Sum.inr ((chartAt H a).symm z) := by
  rw [ChartedSpace.sum_chartAt_inr]
  rfl

theorem chartAt_inl_apply (x y : F × N) :
    chartAt (ModelProd H K) (Prod.map (Sum.inl : F → F ⊕ G) id x)
        (Prod.map (Sum.inl : F → F ⊕ G) id y) =
      chartAt (ModelProd H K) x y := by
  obtain ⟨a, t⟩ := x
  obtain ⟨a', t'⟩ := y
  show ((chartAt H (Sum.inl a : F ⊕ G)) (Sum.inl a'), chartAt K t t') =
    (chartAt H a a', chartAt K t t')
  rw [sum_chartAt_inl_apply]

theorem chartAt_inr_apply (x y : G × N) :
    chartAt (ModelProd H K) (Prod.map (Sum.inr : G → F ⊕ G) id x)
        (Prod.map (Sum.inr : G → F ⊕ G) id y) =
      chartAt (ModelProd H K) x y := by
  obtain ⟨a, t⟩ := x
  obtain ⟨a', t'⟩ := y
  show ((chartAt H (Sum.inr a : F ⊕ G)) (Sum.inr a'), chartAt K t t') =
    (chartAt H a a', chartAt K t t')
  rw [sum_chartAt_inr_apply]

theorem chartAt_inl_symm_apply (x : F × N) (z : ModelProd H K) :
    (chartAt (ModelProd H K) (Prod.map (Sum.inl : F → F ⊕ G) id x)).symm z =
      Prod.map (Sum.inl : F → F ⊕ G) id ((chartAt (ModelProd H K) x).symm z) := by
  obtain ⟨a, t⟩ := x
  obtain ⟨z1, z2⟩ := z
  show ((chartAt H (Sum.inl a : F ⊕ G)).symm z1, (chartAt K t).symm z2) =
    (Sum.inl ((chartAt H a).symm z1), (chartAt K t).symm z2)
  rw [sum_chartAt_inl_symm_apply]

theorem chartAt_inr_symm_apply (x : G × N) (z : ModelProd H K) :
    (chartAt (ModelProd H K) (Prod.map (Sum.inr : G → F ⊕ G) id x)).symm z =
      Prod.map (Sum.inr : G → F ⊕ G) id ((chartAt (ModelProd H K) x).symm z) := by
  obtain ⟨a, t⟩ := x
  obtain ⟨z1, z2⟩ := z
  show ((chartAt H (Sum.inr a : F ⊕ G)).symm z1, (chartAt K t).symm z2) =
    (Sum.inr ((chartAt H a).symm z1), (chartAt K t).symm z2)
  rw [sum_chartAt_inr_symm_apply]

end sum

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The orientation of `(F ⊔ G) × [-1, 1]` that is `o` over `F` and `o'` over `G`. -/
def sum {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [FiniteDimensional ℝ E]
    (o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    (o' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)) :
    ManifoldOrientation (J.prod (𝓡∂ 1)) ((F ⊕ G) × Icc (-1 : ℝ) 1) where
  toFun p := Sum.elim (fun x => o.toFun (x, p.2)) (fun x => o'.toFun (x, p.2)) p.1
  eventually_det_pos := by
    rintro ⟨x | x, t⟩
    · have hemb : IsOpenEmbedding
          (Prod.map (Sum.inl : F → F ⊕ G) (id : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1)) :=
        IsOpenEmbedding.inl.prodMap IsOpenEmbedding.id
      have hn := hemb.map_nhds_eq (x, t)
      rw [show ((Sum.inl x : F ⊕ G), t) = Prod.map Sum.inl id (x, t) from rfl, ← hn,
        Filter.eventually_map]
      filter_upwards [o.eventually_det_pos (x, t)] with y hy b b' hb hb'
      have h := hy b b' hb hb'
      have key := mfderiv_extChartAt_of_embedding (J.prod (𝓡∂ 1))
        (Prod.map (Sum.inl : F → F ⊕ G) (id : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1)) hemb
        chartAt_inl_apply chartAt_inl_symm_apply (x, t) y
      rw [key]
      exact h
    · have hemb : IsOpenEmbedding
          (Prod.map (Sum.inr : G → F ⊕ G) (id : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1)) :=
        IsOpenEmbedding.inr.prodMap IsOpenEmbedding.id
      have hn := hemb.map_nhds_eq (x, t)
      rw [show ((Sum.inr x : F ⊕ G), t) = Prod.map Sum.inr id (x, t) from rfl, ← hn,
        Filter.eventually_map]
      filter_upwards [o'.eventually_det_pos (x, t)] with y hy b b' hb hb'
      have h := hy b b' hb hb'
      have key := mfderiv_extChartAt_of_embedding (J.prod (𝓡∂ 1))
        (Prod.map (Sum.inr : G → F ⊕ G) (id : Icc (-1 : ℝ) 1 → Icc (-1 : ℝ) 1)) hemb
        chartAt_inr_apply chartAt_inr_symm_apply (x, t) y
      rw [key]
      exact h

section orientedCharts

variable {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

theorem extChartAt_inl_apply (x y : F × Icc (-1 : ℝ) 1) :
    extChartAt (J.prod (𝓡∂ 1)) (Prod.map (Sum.inl : F → F ⊕ G) id x)
        (Prod.map (Sum.inl : F → F ⊕ G) id y) =
      extChartAt (J.prod (𝓡∂ 1)) x y := by
  rw [extChartAt_coe, extChartAt_coe, Function.comp_apply, Function.comp_apply,
    chartAt_inl_apply]

theorem extChartAt_inr_apply (x y : G × Icc (-1 : ℝ) 1) :
    extChartAt (J.prod (𝓡∂ 1)) (Prod.map (Sum.inr : G → F ⊕ G) id x)
        (Prod.map (Sum.inr : G → F ⊕ G) id y) =
      extChartAt (J.prod (𝓡∂ 1)) x y := by
  rw [extChartAt_coe, extChartAt_coe, Function.comp_apply, Function.comp_apply,
    chartAt_inr_apply]

variable [FiniteDimensional ℝ E] [IsManifold J ∞ F] [SecondCountableTopology F]
  [IsManifold J ∞ G] [SecondCountableTopology G] [Fact (Module.finrank ℝ E = 2)]

theorem inl_comp_mem_orientedCharts_sum [T2Space G]
    {o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1)}
    (o'' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1))
    {β : C(SkeinCube, F × Icc (-1 : ℝ) 1)} (hβ : β ∈ SkeinCube.orientedCharts o) :
    ((⟨Sum.inl, continuous_inl⟩ : C(F, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β ∈
      SkeinCube.orientedCharts (o.sum o'') := by
  obtain ⟨hT2, U, T, hU, hcube, hT, hinj, hder, hβT⟩ := hβ
  have hF : T2Space F :=
    (isEmbedding_prodMkLeft (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)).t2Space
  refine ⟨inferInstance, U, fun p => Prod.map (Sum.inl : F → F ⊕ G) id (T p), hU, hcube,
    (ContMDiff.inl.prodMap contMDiff_id).comp_contMDiffOn hT,
    fun p hp q hq h => hinj hp hq ((Sum.inl_injective.prodMap Function.injective_id) h),
    fun p hp => ?_, fun q => congrArg (Prod.map (Sum.inl : F → F ⊕ G) id) (hβT q)⟩
  obtain ⟨e, he, hor⟩ := hder p hp
  refine ⟨e, ?_, hor⟩
  rw [he]
  congr 1
  funext y
  exact (extChartAt_inl_apply (T p) (T y)).symm

theorem inr_comp_mem_orientedCharts_sum [T2Space F]
    (o : ManifoldOrientation (J.prod (𝓡∂ 1)) (F × Icc (-1 : ℝ) 1))
    {o'' : ManifoldOrientation (J.prod (𝓡∂ 1)) (G × Icc (-1 : ℝ) 1)}
    {β : C(SkeinCube, G × Icc (-1 : ℝ) 1)} (hβ : β ∈ SkeinCube.orientedCharts o'') :
    ((⟨Sum.inr, continuous_inr⟩ : C(G, F ⊕ G)).prodMap (ContinuousMap.id _)).comp β ∈
      SkeinCube.orientedCharts (o.sum o'') := by
  obtain ⟨hT2, U, T, hU, hcube, hT, hinj, hder, hβT⟩ := hβ
  have hG : T2Space G :=
    (isEmbedding_prodMkLeft (⟨0, by norm_num, by norm_num⟩ : Icc (-1 : ℝ) 1)).t2Space
  refine ⟨inferInstance, U, fun p => Prod.map (Sum.inr : G → F ⊕ G) id (T p), hU, hcube,
    (ContMDiff.inr.prodMap contMDiff_id).comp_contMDiffOn hT,
    fun p hp q hq h => hinj hp hq ((Sum.inr_injective.prodMap Function.injective_id) h),
    fun p hp => ?_, fun q => congrArg (Prod.map (Sum.inr : G → F ⊕ G) id) (hβT q)⟩
  obtain ⟨e, he, hor⟩ := hder p hp
  refine ⟨e, ?_, hor⟩
  rw [he]
  congr 1
  funext y
  exact (extChartAt_inr_apply (T p) (T y)).symm

end orientedCharts

end ManifoldOrientation
