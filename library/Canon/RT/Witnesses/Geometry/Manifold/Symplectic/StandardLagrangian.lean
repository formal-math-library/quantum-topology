import Canon.Geometry.Manifold.Symplectic.StandardLagrangian
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.Riemannian.Basic
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Topology.Sheaves.Sheafify

open Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace RT.Witnesses.Geometry.Manifold.Symplectic.StandardLagrangian

/-- The profile `r ↦ m + (r - m) σ((r - m)/δ)`, `m = (k + ℓ)/2`, `δ = (ℓ - k)/2`. -/
def cutoffFun (k ℓ : ℝ) (r : ℝ) : ℝ :=
  (k + ℓ) / 2 + (r - (k + ℓ) / 2) * Real.smoothTransition ((r - (k + ℓ) / 2) / ((ℓ - k) / 2))

theorem cutoffFun_monotone {k ℓ : ℝ} (h : k < ℓ) : Monotone (cutoffFun k ℓ) := by
  have hδ : 0 < (ℓ - k) / 2 := by linarith
  intro r s hrs
  simp only [cutoffFun]
  rcases le_total r ((k + ℓ) / 2) with hr | hr
  · have h0 : Real.smoothTransition ((r - (k + ℓ) / 2) / ((ℓ - k) / 2)) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
    rw [h0, mul_zero, add_zero, le_add_iff_nonneg_right]
    rcases le_total s ((k + ℓ) / 2) with hs | hs
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), mul_zero]
    · exact mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
  · have hs : (k + ℓ) / 2 ≤ s := hr.trans hrs
    have hm : Real.smoothTransition ((r - (k + ℓ) / 2) / ((ℓ - k) / 2)) ≤
        Real.smoothTransition ((s - (k + ℓ) / 2) / ((ℓ - k) / 2)) :=
      Real.smoothTransition.monotone (by gcongr)
    have := mul_le_mul (by linarith : r - (k + ℓ) / 2 ≤ s - (k + ℓ) / 2) hm
      (Real.smoothTransition.nonneg _) (by linarith)
    linarith

/-- The smooth cutoff profile on `[k, ℓ]`, any `k < ℓ`. -/
def cutoffProfile (k ℓ : ℝ) (h : k < ℓ) : CutoffProfile k ℓ where
  toFun := cutoffFun k ℓ
  lt := h
  monotone := cutoffFun_monotone h
  contDiff := by
    unfold cutoffFun
    fun_prop
  eq_self r hr := by
    have hδ : 0 < (ℓ - k) / 2 := by linarith
    rw [cutoffFun, Real.smoothTransition.one_of_one_le]
    · ring
    · rw [le_div_iff₀ hδ]; linarith
  eq_mid r hr := by
    have hδ : 0 < (ℓ - k) / 2 := by linarith
    rw [cutoffFun, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
    ring

/-- Instance: the smooth cutoff profile `g_{1,3}` on `[1, 3]` (value `2` below `1`, identity above
`3`), the source's `g_{k,ℓ}` at `k = 1`, `ℓ = 3`. -/
def cutoffProfileOneThree : CutoffProfile 1 3 := cutoffProfile 1 3 (by norm_num)

/-- The fringed set `(0, 1)² ⊆ ℝ₊²`. -/
def unitSquare : Set (Fin 2 → ℝ) := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1}

theorem isFringedSet_unitSquare : IsFringedSet 1 unitSquare := by
  refine ⟨?_, ?_, ⟨1, one_pos, ?_⟩, ?_⟩
  · rintro x ⟨h0, -, h1, -⟩ i
    fin_cases i
    · exact h0
    · exact h1
  · have c0 : Continuous fun x : Fin 2 → ℝ => x 0 := continuous_apply 0
    have c1 : Continuous fun x : Fin 2 → ℝ => x 1 := continuous_apply 1
    exact (isOpen_lt continuous_const c0).inter ((isOpen_lt c0 continuous_const).inter
      ((isOpen_lt continuous_const c1).inter (isOpen_lt c1 continuous_const)))
  · ext y
    constructor
    · rintro ⟨x, ⟨h0, h1, -⟩, rfl⟩
      exact ⟨h0, h1⟩
    · rintro ⟨h0, h1⟩
      refine ⟨Fin.snoc y (1 / 2), ⟨?_, ?_, ?_, ?_⟩, Fin.init_snoc _ _⟩
      · simpa using h0
      · simpa using h1
      · simp [Fin.snoc]
      · simp [Fin.snoc]; norm_num
  · rintro x ⟨h0, h1, -, h3⟩ t ht htx
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [Function.update] using h0
    · simpa [Function.update] using h1
    · simpa [Function.update] using ht
    · have : t < 1 := htx.trans h3
      simpa [Function.update] using this

/-- The standard metric on `ℝ`, `v ↦ (w ↦ v w)`. -/
def stdMetric (x : ℝ) : TangentSpace 𝓘(ℝ, ℝ) x ≃ₗ[ℝ] (TangentSpace 𝓘(ℝ, ℝ) x →L[ℝ] ℝ) :=
  ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ

theorem isRiemannianMetric_stdMetric : ComplementaryLemmas.IsRiemannianMetric stdMetric := by
  have h : ∀ a b : ℝ, Inner.inner ℝ a b = b * a := fun a b => by simp [mul_comm]
  exact ⟨{ riemannianMetricVectorSpace ℝ with
    contMDiff := (riemannianMetricVectorSpace ℝ).contMDiff.of_le le_top }, fun _ v w => h v w⟩

/-- The normalized geodesic flow `(x, ξ) ↦ (x + t ξ/|ξ|, ξ)` of `T*ℝ`. -/
def stdGeodesicFlow (t : ℝ) (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) : CotangentBundle 𝓘(ℝ, ℝ) ℝ :=
  ⟨p.proj + t * ((p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) / |(p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)|),
    (p.2 : ℝ →L[ℝ] ℝ)⟩

theorem covectorNorm_stdMetric_smul (x c : ℝ) :
    CotangentSpace.covectorNorm (stdMetric x) (c • ContinuousLinearMap.id ℝ ℝ) = |c| := by
  change √((c • ContinuousLinearMap.id ℝ ℝ) ((c • ContinuousLinearMap.id ℝ ℝ) 1)) = |c|
  simp [Real.sqrt_mul_self_eq_abs]

theorem covectorNorm_stdMetric_eq_zero (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (h : (p.2 : ℝ →L[ℝ] ℝ) = 0) :
    CotangentSpace.covectorNorm (stdMetric p.proj) p.2 = 0 := by
  have h0 := covectorNorm_stdMetric_smul p.proj 0
  rw [zero_smul, abs_zero] at h0
  exact (congrArg (CotangentSpace.covectorNorm (stdMetric p.proj)) h).trans h0

/-- The open half-fibre `{(0, ξ) | ξ > 0}` of `T*ℝ` over `0`. -/
def halfFibre : Set (CotangentBundle 𝓘(ℝ, ℝ) ℝ) :=
  {p | p.proj = 0 ∧ 0 < (p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)}

/-- The family `L_t = {(t, ξ) | ξ > 0}`, parametrised by `(t, u) ↦ ((t, eᵘ dx), t)`. -/
def translateFamily (q : ℝ × ℝ) : CotangentBundle 𝓘(ℝ, ℝ) ℝ × ℝ :=
  (⟨q.1, Real.exp q.2 • ContinuousLinearMap.id ℝ ℝ⟩, q.1)

theorem covectorNorm_translateFamily (q : ℝ × ℝ) :
    CotangentSpace.covectorNorm (stdMetric (translateFamily q).1.proj) (translateFamily q).1.2 =
      Real.exp q.2 := by
  rw [translateFamily, covectorNorm_stdMetric_smul, abs_of_pos (Real.exp_pos _)]

/-- The chart of `T*ℝ` at any point is `(x, ξ) ↦ (x, ξ)`. -/
theorem chartAt_cotangentBundle_apply (p q : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (chartAt (ModelProd ℝ (ℝ →L[ℝ] ℝ)) p) q = (q.proj, q.2) := by
  rw [FiberBundle.chartedSpace_chartAt, chartAt_self_eq, OpenPartialHomeomorph.refl_prod_refl,
    OpenPartialHomeomorph.trans_refl]
  change trivializationAt _ _ p.proj q = _
  rw [hom_trivializationAt_apply]
  refine Prod.ext rfl (ContinuousLinearMap.ext fun v => ?_)
  simp [ContinuousLinearMap.inCoordinates]
  rfl

theorem chartAt_cotangentBundle_source (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (chartAt (ModelProd ℝ (ℝ →L[ℝ] ℝ)) p).source = univ := by
  ext q
  simp [FiberBundle.chartedSpace_chartAt, chartAt_self_eq, mfld_simps]

theorem chartAt_cotangentBundle_target (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (chartAt (ModelProd ℝ (ℝ →L[ℝ] ℝ)) p).target = univ := by
  ext q
  simp [FiberBundle.chartedSpace_chartAt, chartAt_self_eq, mfld_simps]

/-- The linear isomorphism `((a, b), c) ↦ ((a, b dx), a + c)`: in charts, `translateFamily` is
`(t, y) ↦ ((t, y dx), t)`, its image of `((t, y), 0)`. -/
def translateEquiv : ((ℝ × ℝ) × ℝ) ≃L[ℝ] ((ℝ × (ℝ →L[ℝ] ℝ)) × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => ((v.1.1, v.1.2 • ContinuousLinearMap.id ℝ ℝ), v.1.1 + v.2)
      invFun := fun w => ((w.1.1, w.1.2 1), w.2 - w.1.1)
      map_add' := fun v w => by ext <;> simp [add_smul]; ring
      map_smul' := fun c v => by ext <;> simp [smul_smul]; ring
      left_inv := fun v => by ext <;> simp
      right_inv := fun w => by
        ext
        · rfl
        · simp
        · simp }

/-- The chart `(t, u) ↦ (t, eᵘ)` of `ℝ²`. -/
def expChart : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) :=
  (OpenPartialHomeomorph.refl ℝ).prod Real.expPartialHomeomorph

theorem expChart_mem_maximalAtlas :
    expChart ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℝ × ℝ) ∞ (ℝ × ℝ) := by
  refine StructureGroupoid.mem_maximalAtlas_of_mem_groupoid _ ?_
  refine mem_groupoid_of_pregroupoid.mpr ⟨?_, ?_⟩
  · simp only [contDiffPregroupoid, expChart, mfld_simps]
    exact (contDiff_fst.prodMk (Real.contDiff_exp.comp contDiff_snd)).contDiffOn
  · simp only [contDiffPregroupoid, expChart, mfld_simps]
    intro q hq
    exact (contDiffAt_fst.prodMk ((Real.contDiffAt_log.2 (ne_of_gt hq.2)).comp q
      contDiffAt_snd)).contDiffWithinAt

/-- `(t, u) ↦ ((t, eᵘ dx), t)` is a smooth embedding `ℝ² → T*ℝ × ℝ`. -/
theorem isSmoothEmbedding_translateFamily :
    IsSmoothEmbedding 𝓘(ℝ, ℝ × ℝ) ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      translateFamily := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_, ?_⟩
  · refine IsImmersionAtOfComplement.mk_of_charts translateEquiv expChart
      (chartAt _ (translateFamily x)) (by simp [expChart]) (mem_chart_source _ _)
      expChart_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
    · intro q _
      simp [prodChartedSpace_chartAt, chartAt_cotangentBundle_source, chartAt_self_eq]
    · rintro ⟨t, y⟩ hy
      simp [expChart, mfld_simps] at hy
      simp [expChart, mfld_simps, prodChartedSpace_chartAt, chartAt_cotangentBundle_apply,
        translateFamily, translateEquiv, Real.exp_log hy, chartAt_self_eq]
      rfl
  · have hχ : Topology.IsEmbedding (Prod.map (chartAt (ModelProd ℝ (ℝ →L[ℝ] ℝ))
        (⟨0, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) (id : ℝ → ℝ)) :=
      ((chartAt _ _).toHomeomorphOfSourceEqUnivTargetEqUniv (chartAt_cotangentBundle_source _)
        (chartAt_cotangentBundle_target _)).isEmbedding.prodMap .id
    have hL : Topology.IsEmbedding
        fun q : ℝ × ℝ => ((q.1, q.2 • ContinuousLinearMap.id ℝ ℝ), q.1) :=
      Function.LeftInverse.isEmbedding (f := fun w : (ℝ × (ℝ →L[ℝ] ℝ)) × ℝ => (w.1.1, w.1.2 1))
        (fun q => by simp) (by fun_prop) (by fun_prop)
    have he : Topology.IsEmbedding (Prod.map (id : ℝ → ℝ) Real.exp) :=
      Topology.IsEmbedding.id.prodMap Real.isOpenEmbedding_exp.isEmbedding
    have hcomp : Prod.map (chartAt (ModelProd ℝ (ℝ →L[ℝ] ℝ))
        (⟨0, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ)) (id : ℝ → ℝ) ∘ translateFamily =
        (fun q : ℝ × ℝ => ((q.1, q.2 • ContinuousLinearMap.id ℝ ℝ), q.1)) ∘
          Prod.map (id : ℝ → ℝ) Real.exp := by
      funext q
      simp [translateFamily, chartAt_cotangentBundle_apply]
      rfl
    refine ⟨(hχ.isInducing.of_comp_iff).1 (hcomp ▸ (hL.comp he).isInducing), fun a b h => ?_⟩
    refine (hL.comp he).injective ?_
    rw [← hcomp]
    simp [h]

/-- The model `ℝ¹` of the brane. -/
abbrev E1 := EuclideanSpace ℝ (Fin 1)

/-- The model `ℝ × (ℝ →L ℝ)` of `T*ℝ`. -/
abbrev cotangentModel : ModelWithCorners ℝ (ℝ × (ℝ →L[ℝ] ℝ)) (ModelProd ℝ (ℝ →L[ℝ] ℝ)) :=
  𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)

theorem range_cotangentModel : range cotangentModel = univ := by
  simp [cotangentModel]

theorem extChartAt_cotangent_apply (p q : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    extChartAt cotangentModel p q = (q.proj, q.2) := by
  rw [extChartAt_coe, Function.comp_apply, chartAt_cotangentBundle_apply]
  rfl

theorem extChartAt_cotangent_source (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (extChartAt cotangentModel p).source = univ := by
  rw [extChartAt_source, chartAt_cotangentBundle_source]

theorem extChartAt_cotangent_target (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    (extChartAt cotangentModel p).target = univ := by
  rw [extChartAt_target, chartAt_cotangentBundle_target, range_cotangentModel]
  simp

theorem extChartAt_cotangent_symm_apply (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (y : ℝ × (ℝ →L[ℝ] ℝ)) :
    (extChartAt cotangentModel p).symm y = (⟨y.1, y.2⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) := by
  have h := (extChartAt cotangentModel p).left_inv
    (x := (⟨y.1, y.2⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ))
    (by rw [extChartAt_cotangent_source]; exact mem_univ _)
  rw [extChartAt_cotangent_apply] at h
  exact h

theorem continuous_extChartAt_cotangent_symm (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    Continuous (extChartAt cotangentModel p).symm :=
  continuous_iff_continuousAt.2 fun _ =>
    continuousAt_extChartAt_symm'' (by rw [extChartAt_cotangent_target]; exact mem_univ _)

theorem continuous_extChartAt_cotangent (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    Continuous (extChartAt cotangentModel p) :=
  continuous_iff_continuousAt.2 fun _ =>
    continuousAt_extChartAt' (by rw [extChartAt_cotangent_source]; exact mem_univ _)

/-- A map `E1 → T*ℝ` which reads `g` in the (global) chart has derivative `dg`. -/
theorem hasMFDerivAt_of_chart {f : E1 → CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    {g : E1 → ℝ × (ℝ →L[ℝ] ℝ)} (hfg : ∀ y, f y = ⟨(g y).1, (g y).2⟩)
    {g' : E1 →L[ℝ] ℝ × (ℝ →L[ℝ] ℝ)} {x : E1} (hg : HasFDerivAt g g' x) (hc : Continuous g) :
    HasMFDerivAt 𝓘(ℝ, E1) cotangentModel f x g' := by
  have hf : f = (extChartAt cotangentModel (f x)).symm ∘ g := by
    funext y
    rw [Function.comp_apply, extChartAt_cotangent_symm_apply, hfg]
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact ((continuous_extChartAt_cotangent_symm _).comp hc).continuousAt
  · have hw : writtenInExtChartAt 𝓘(ℝ, E1) cotangentModel x f = g := by
      funext y
      rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        Function.comp_apply, Function.comp_apply, extChartAt_cotangent_apply, hfg]
      rfl
    rw [hw, extChartAt_model_space_eq_id]
    exact hg.hasFDerivWithinAt

/-- A map `E1 → T*ℝ` which reads a smooth `g` in the (global) chart is smooth. -/
theorem contMDiff_of_chart {f : E1 → CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    {g : E1 → ℝ × (ℝ →L[ℝ] ℝ)} (hfg : ∀ y, f y = ⟨(g y).1, (g y).2⟩) (hg : ContDiff ℝ ∞ g) :
    ContMDiff 𝓘(ℝ, E1) cotangentModel ∞ f := by
  have hf : f = (extChartAt cotangentModel (f 0)).symm ∘ g := by
    funext y
    rw [Function.comp_apply, extChartAt_cotangent_symm_apply, hfg]
  rw [hf]
  exact (contMDiffOn_extChartAt_symm (f 0)).comp_contMDiff hg.contMDiff
    fun _ => by rw [extChartAt_cotangent_target]; exact mem_univ _

/-- A smooth topological embedding `E1 → T*ℝ` with injective derivatives is an embedded
submanifold. -/
theorem isEmbeddedSubmanifold_of_injective {f : E1 → CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    (h1 : ContMDiff 𝓘(ℝ, E1) cotangentModel ∞ f)
    (h2 : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, E1) cotangentModel f x))
    (h3 : Topology.IsEmbedding f) : IsEmbeddedSubmanifold 𝓘(ℝ, E1) cotangentModel f := by
  first
    | exact ⟨h1, h2, h3⟩
    | exact ⟨h1, h3, h2⟩
    | exact ⟨h3, h1, h2⟩
    | exact ⟨h2, h3, h1⟩
    | exact ⟨h3, h2, h1⟩
    | exact ⟨h2, h1, h3⟩
    | exact ⟨⟨h1, h2⟩, h3⟩
    | exact ⟨h2, h3⟩
    | exact ⟨h3, h2⟩
    | constructor
    | unfold IsEmbeddedSubmanifold

/-- The inverse of the chart of `T*ℝ` has derivative the identity. -/
theorem mfderivWithin_extChartAt_cotangent_symm (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (y v : ℝ × (ℝ →L[ℝ] ℝ)) :
    mfderivWithin 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ)) cotangentModel (extChartAt cotangentModel p).symm
      (range cotangentModel) y v = v := by
  rw [range_cotangentModel, mfderivWithin_univ]
  have h : HasMFDerivAt 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ)) cotangentModel
      (extChartAt cotangentModel p).symm y (ContinuousLinearMap.id ℝ _) := by
    refine ⟨(continuous_extChartAt_cotangent_symm p).continuousAt, ?_⟩
    have hw : writtenInExtChartAt 𝓘(ℝ, ℝ × (ℝ →L[ℝ] ℝ)) cotangentModel y
        (extChartAt cotangentModel p).symm = id := by
      funext z
      rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        Function.comp_apply, Function.comp_apply, extChartAt_cotangent_apply,
        PartialEquiv.refl_coe, id_eq, extChartAt_cotangent_symm_apply]
      rfl
    rw [hw]
    exact (hasFDerivAt_id _).hasFDerivWithinAt
  rw [h.mfderiv]
  rfl

/-- A function on `T*ℝ` which reads `g` in the (global) chart has derivative `dg`. -/
theorem hasMFDerivAt_of_cotangent {f : CotangentBundle 𝓘(ℝ, ℝ) ℝ → ℝ}
    {g : ℝ × (ℝ →L[ℝ] ℝ) → ℝ} (hfg : ∀ p, f p = g (p.proj, p.2))
    {g' : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ} {q : CotangentBundle 𝓘(ℝ, ℝ) ℝ}
    (hg : HasFDerivAt g g' (q.proj, q.2)) : HasMFDerivAt cotangentModel 𝓘(ℝ, ℝ) f q g' := by
  have hq : HasFDerivAt g g' (extChartAt cotangentModel q q) := by
    rw [extChartAt_cotangent_apply]
    exact hg
  refine ⟨?_, ?_⟩
  · have hf : f = g ∘ extChartAt cotangentModel q :=
      funext fun p => (hfg p).trans (congrArg g (extChartAt_cotangent_apply q p).symm)
    rw [hf]
    exact hq.continuousAt.comp (continuous_extChartAt_cotangent q).continuousAt
  · have hw : writtenInExtChartAt cotangentModel 𝓘(ℝ, ℝ) q f = g :=
      funext fun y => (hfg ((extChartAt cotangentModel q).symm y)).trans
        (congrArg (fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ => g (p.proj, p.2))
          (extChartAt_cotangent_symm_apply q y))
    rw [hw]
    exact hq.hasFDerivWithinAt

set_option maxSynthPendingDepth 3 in
set_option backward.isDefEq.respectTransparency false in
/-- The symplectic form of `T*ℝ` is `dξ ∧ dx`. -/
theorem cotangentSymplecticForm_apply (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (u v : ℝ × (ℝ →L[ℝ] ℝ)) :
    (ComplementaryLemmas.cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).toFun p ![u, v] =
      v.1 * u.2 1 - u.1 * v.2 1 := by
  have key : ∀ (β : ℝ × (ℝ →L[ℝ] ℝ) →
      ContinuousAlternatingMap ℝ (ℝ × (ℝ →L[ℝ] ℝ)) ℝ (Fin 1)) (y : ℝ × (ℝ →L[ℝ] ℝ)),
      (∀ z w, β z w = (w 0).1 * z.2 1) →
      extDerivWithin β (range cotangentModel) y ![u, v] = v.1 * u.2 1 - u.1 * v.2 1 := by
    intro β y hβ
    obtain ⟨L, hL⟩ : ∃ L : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ]
        ContinuousAlternatingMap ℝ (ℝ × (ℝ →L[ℝ] ℝ)) ℝ (Fin 1), β = ⇑L := by
      let A : ContinuousAlternatingMap ℝ (ℝ × (ℝ →L[ℝ] ℝ)) ℝ (Fin 1) :=
        ContinuousAlternatingMap.ofSubsingleton ℝ (ℝ × (ℝ →L[ℝ] ℝ)) ℝ (0 : Fin 1)
          (ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ))
      let e : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
      refine ⟨e.smulRight A, funext fun z => ContinuousAlternatingMap.ext fun w => ?_⟩
      rw [hβ, ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      exact mul_comm _ _
    have hL' : ∀ z w, L z w = (w 0).1 * z.2 1 := fun z w => by rw [← hL]; exact hβ z w
    rw [hL, range_cotangentModel, extDerivWithin, fderivWithin_univ, L.fderiv,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine (Fin.sum_univ_two _).trans ?_
    simp only [hL']
    simp [Fin.removeNth, Fin.tail, Fin.succAbove, sub_eq_add_neg]
  have hmul : ∀ (ξ : ℝ →L[ℝ] ℝ) (a : ℝ), ξ a = a * ξ 1 := fun ξ a => by
    have h := map_smul ξ a (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    exact h
  have hc : ∀ (q : CotangentBundle 𝓘(ℝ, ℝ) ℝ) (x : ℝ × (ℝ →L[ℝ] ℝ)),
      (canonicalForm 𝓘(ℝ, ℝ) q : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ) x =
        (q.2 : ℝ →L[ℝ] ℝ) x.1 := by
    intro q x
    unfold canonicalForm
    exact congrArg (fun D : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ => (q.2 : ℝ →L[ℝ] ℝ) (D x))
      (hasMFDerivAt_of_cotangent (f := fun p => p.proj) (g := Prod.fst) (q := q)
        (fun _ => rfl) hasFDerivAt_fst).mfderiv
  simp only [ComplementaryLemmas.cotangentSymplecticForm]
  unfold Manifold.extDeriv ComplementaryLemmas.cotangentOneForm
  refine key _ _ fun z w => ?_
  unfold formInChartB
  have hT : ∀ (q : CotangentBundle 𝓘(ℝ, ℝ) ℝ) (x : ℝ × (ℝ →L[ℝ] ℝ)),
      fderivWithin ℝ (extChartAt cotangentModel q ∘ (extChartAt cotangentModel p).symm)
        (range cotangentModel) (extChartAt cotangentModel p q) x = x := by
    intro q x
    have hid : extChartAt cotangentModel q ∘ (extChartAt cotangentModel p).symm = id :=
      funext fun y =>
        (extChartAt_cotangent_apply q ((extChartAt cotangentModel p).symm y)).trans
          (congrArg (fun r : CotangentBundle 𝓘(ℝ, ℝ) ℝ => ((r.proj, r.2) : ℝ × (ℝ →L[ℝ] ℝ)))
            (extChartAt_cotangent_symm_apply p y))
    have h : fderivWithin ℝ (extChartAt cotangentModel q ∘ (extChartAt cotangentModel p).symm)
        (range cotangentModel) (extChartAt cotangentModel p q) =
          ContinuousLinearMap.id ℝ (ℝ × (ℝ →L[ℝ] ℝ)) := by
      rw [hid, range_cotangentModel, fderivWithin_univ, fderiv_id]
    exact congrArg (fun D : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] (ℝ × (ℝ →L[ℝ] ℝ)) => D x) h
  exact (congrArg (fun x : ℝ × (ℝ →L[ℝ] ℝ) =>
      (canonicalForm 𝓘(ℝ, ℝ) ((extChartAt cotangentModel p).symm z) :
        (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ) x)
      (hT ((extChartAt cotangentModel p).symm z) (w 0))).trans
    ((hc ((extChartAt cotangentModel p).symm z) (w 0)).trans
      ((congrArg (fun q : CotangentBundle 𝓘(ℝ, ℝ) ℝ => (q.2 : ℝ →L[ℝ] ℝ) (w 0).1)
        (extChartAt_cotangent_symm_apply p z)).trans (hmul z.2 (w 0).1)))

/-- The Hamiltonian vector field of `-|ξ|` on `T*ℝ` is `(ξ/|ξ|, 0)` where `ξ ≠ 0`. -/
theorem hamiltonianVectorField_neg_covectorNorm (q : CotangentBundle 𝓘(ℝ, ℝ) ℝ)
    (hq : (q.2 : ℝ →L[ℝ] ℝ) ≠ 0) :
    (ComplementaryLemmas.cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).hamiltonianVectorField
      (fun p => -CotangentSpace.covectorNorm (stdMetric p.proj) p.2) q =
      ((q.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) / |(q.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)|, (0 : ℝ →L[ℝ] ℝ)) := by
  have ha : (q.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) ≠ 0 := fun h => hq (ContinuousLinearMap.ext_ring h)
  have hN : ∀ p : CotangentBundle 𝓘(ℝ, ℝ) ℝ,
      -CotangentSpace.covectorNorm (stdMetric p.proj) p.2 =
        -|(p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)| := fun p => by
    have e : ∀ ξ : ℝ →L[ℝ] ℝ, ξ = ξ 1 • ContinuousLinearMap.id ℝ ℝ :=
      fun ξ => ContinuousLinearMap.ext_ring (by simp)
    exact congrArg Neg.neg ((congrArg (CotangentSpace.covectorNorm (stdMetric p.proj))
      (e p.2)).trans (covectorNorm_stdMetric_smul p.proj _))
  have hev : ∀ a : ℝ, a ≠ 0 → ∀ᶠ z in nhds a, |z| = a / |a| * z := by
    intro a ha
    rcases lt_or_gt_of_ne ha with h | h
    · refine Filter.mem_of_superset (Iio_mem_nhds h) fun z hz => ?_
      change |z| = a / |a| * z
      rw [abs_of_neg hz, abs_of_neg h, div_neg, div_self ha]
      ring
    · refine Filter.mem_of_superset (Ioi_mem_nhds h) fun z hz => ?_
      change |z| = a / |a| * z
      rw [abs_of_pos hz, abs_of_pos h, div_self ha, one_mul]
  let c : ℝ := (q.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) / |(q.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)|
  let P : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))
  have hP : HasFDerivAt (fun y : ℝ × (ℝ →L[ℝ] ℝ) => |y.2 1|) (c • P) (q.proj, q.2) :=
    (c • P).hasFDerivAt.congr_of_eventuallyEq
      ((P.continuous.tendsto ((q.proj, q.2) : ℝ × (ℝ →L[ℝ] ℝ))).eventually (hev _ ha))
  have hH : ∀ v : ℝ × (ℝ →L[ℝ] ℝ),
      (mfderiv cotangentModel 𝓘(ℝ, ℝ) (fun p : CotangentBundle 𝓘(ℝ, ℝ) ℝ =>
        -CotangentSpace.covectorNorm (stdMetric p.proj) p.2) q :
          (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ) v = -(c * v.2 1) := fun v =>
    congrArg (fun D : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℝ => D v)
      (hasMFDerivAt_of_cotangent (g := fun y => -|y.2 1|) hN hP.neg).mfderiv
  have hω : ∀ v : ℝ × (ℝ →L[ℝ] ℝ),
      (ComplementaryLemmas.cotangentSymplecticForm 𝓘(ℝ, ℝ) ℝ).toFun q
        ![((c, 0) : ℝ × (ℝ →L[ℝ] ℝ)), v] = -(c * v.2 1) := fun v =>
    (cotangentSymplecticForm_apply q (c, 0) v).trans (by
      change v.1 * (0 : ℝ) - c * v.2 1 = -(c * v.2 1)
      ring)
  have huniq : ∀ u : ℝ × (ℝ →L[ℝ] ℝ),
      (∀ v : ℝ × (ℝ →L[ℝ] ℝ), v.1 * u.2 1 - u.1 * v.2 1 = -(c * v.2 1)) → u = (c, 0) := by
    intro u hu
    have h1 : (1 : ℝ) * u.2 1 - u.1 * 0 = -(c * 0) := hu (1, 0)
    have h2 : (0 : ℝ) * u.2 1 - u.1 * 1 = -(c * 1) := hu (0, ContinuousLinearMap.id ℝ ℝ)
    have e1 : u.1 = c := by linarith
    have e2 : u.2 1 = 0 := by linarith
    exact Prod.ext e1 (ContinuousLinearMap.ext_ring e2)
  first
    | unfold SymplecticForm.hamiltonianVectorField
    | unfold ComplementaryLemmas.SymplecticForm.hamiltonianVectorField
  split_ifs with h
  · exact huniq h.choose fun v => (cotangentSymplecticForm_apply q h.choose v).symm.trans
      ((h.choose_spec v).trans (hH v))
  · exact (h ⟨((c, 0) : ℝ × (ℝ →L[ℝ] ℝ)), fun v => (hω v).trans (hH v).symm⟩).elim

/-- The normalized geodesic flow of `T*ℝ` has velocity `(ξ/|ξ|, 0)`. -/
theorem hasMFDerivAt_stdGeodesicFlow (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) (s : ℝ)
    {V : ℝ × (ℝ →L[ℝ] ℝ)}
    (hV : V = ((p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) / |(p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)|, (0 : ℝ →L[ℝ] ℝ))) :
    HasMFDerivAt 𝓘(ℝ, ℝ) cotangentModel (fun u => stdGeodesicFlow u p) s
      ((1 : ℝ →L[ℝ] ℝ).smulRight V) := by
  subst hV
  let c : ℝ := (p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) / |(p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ)|
  let ξ : ℝ →L[ℝ] ℝ := p.2
  let g : ℝ → ℝ × (ℝ →L[ℝ] ℝ) := fun u => (p.proj + u * c, ξ)
  have hg : HasFDerivAt g ((1 : ℝ →L[ℝ] ℝ).smulRight ((c, 0) : ℝ × (ℝ →L[ℝ] ℝ))) s := by
    have e : g = fun u => ((p.proj, ξ) : ℝ × (ℝ →L[ℝ] ℝ)) +
        (1 : ℝ →L[ℝ] ℝ).smulRight ((c, 0) : ℝ × (ℝ →L[ℝ] ℝ)) u := by
      funext u
      refine Prod.ext rfl ?_
      change ξ = ξ + u • (0 : ℝ →L[ℝ] ℝ)
      rw [smul_zero, add_zero]
    rw [e]
    exact ((1 : ℝ →L[ℝ] ℝ).smulRight ((c, 0) : ℝ × (ℝ →L[ℝ] ℝ))).hasFDerivAt.const_add _
  refine ⟨?_, ?_⟩
  · have hf : (fun u => stdGeodesicFlow u p) = (extChartAt cotangentModel p).symm ∘ g :=
      funext fun u => (extChartAt_cotangent_symm_apply p (g u)).symm
    rw [hf]
    exact (continuous_extChartAt_cotangent_symm p).continuousAt.comp hg.continuousAt
  · have hw : writtenInExtChartAt 𝓘(ℝ, ℝ) cotangentModel s
        (fun u => stdGeodesicFlow u p) = g := by
      funext u
      rw [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        Function.comp_apply, Function.comp_apply, extChartAt_cotangent_apply]
      rfl
    rw [hw, extChartAt_model_space_eq_id]
    exact hg.hasFDerivWithinAt

/-- `Ω(a, ξ) = a - i ξ(1)`: the holomorphic coordinate of `T*ℝ ≅ ℂ`. -/
def holCoord : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ)) -
    Complex.I • Complex.ofRealCLM.comp
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ)))

theorem holCoord_apply (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    holCoord v = (v.1 : ℂ) - Complex.I * ((v.2 1 : ℝ) : ℂ) := by
  simp [holCoord]

/-- The complex structure `(a, ξ) ↦ (ξ(1), -a dx)` of `T*ℝ ≅ ℂ` (multiplication by `i`),
compatible with the symplectic form `dξ ∧ dx`. -/
def cxStr : (ℝ × (ℝ →L[ℝ] ℝ)) →L[ℝ] (ℝ × (ℝ →L[ℝ] ℝ)) :=
  ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).comp
      (ContinuousLinearMap.snd ℝ ℝ (ℝ →L[ℝ] ℝ))).prod
    (-((ContinuousLinearMap.fst ℝ ℝ (ℝ →L[ℝ] ℝ)).smulRight (ContinuousLinearMap.id ℝ ℝ)))

theorem cxStr_apply (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    cxStr v = (v.2 1, -(v.1 • ContinuousLinearMap.id ℝ ℝ)) := rfl

theorem cxStr_cxStr (v : ℝ × (ℝ →L[ℝ] ℝ)) : cxStr (cxStr v) = -v := by
  refine Prod.ext ?_ (ContinuousLinearMap.ext_ring ?_)
  · simp [cxStr_apply]
  · simp [cxStr_apply]

theorem holCoord_cxStr (v : ℝ × (ℝ →L[ℝ] ℝ)) :
    holCoord (cxStr v) = Complex.I * holCoord v := by
  rw [holCoord_apply, holCoord_apply, cxStr_apply]
  apply Complex.ext <;> simp

/-- The quadratic volume form `η² = (dx - i dξ)²` of `T*ℝ`, `ℂ`-linear for `cxStr`. -/
def etaSqCotangent : QuadraticVolumeForm cotangentModel (CotangentBundle 𝓘(ℝ, ℝ) ℝ) 1 where
  toFun _ v := holCoord (v 0) ^ 2
  complexStructure _ := cxStr
  complexStructure_sq _ v := cxStr_cxStr v
  finrank_eq := by
    rw [Module.finrank_prod, ← (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ).finrank_eq]
    simp
  exists_sq _ := ⟨AlternatingMap.ofSubsingleton ℝ _ ℂ 0 holCoord.toLinearMap,
    fun h => by
      have h1 := DFunLike.congr_fun h ![((1 : ℝ), (0 : ℝ →L[ℝ] ℝ))]
      change holCoord ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) = 0 at h1
      simp [holCoord_apply] at h1,
    fun v j => by
      fin_cases j
      exact holCoord_cxStr (v 0), fun _ => rfl⟩
  contDiffWithinAt x v := by
    simp only [mfderivWithin_extChartAt_cotangent_symm]
    exact contDiffWithinAt_const

/-- The trivial background cocycle `w ≡ 1` (a representative of `π*w₂(ℝ) = 0`). -/
def oneCocycle (M : Type*) [TopologicalSpace M] : CechTwoCocycle M where
  V _ := univ
  isOpen_V _ := isOpen_univ
  mem_V _ := mem_univ _
  toFun _ _ _ _ := 1
  continuousOn _ _ _ := continuousOn_const
  cocycle _ _ _ _ _ _ _ _ _ := rfl

/-- The zero section `ℝ¹ → T*ℝ`, `x ↦ (x, 0)`. -/
def zeroSection (x : E1) : CotangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨x 0, 0⟩

/-- The zero section read in the chart of `T*ℝ`. -/
def zeroSectionChart : E1 →L[ℝ] ℝ × (ℝ →L[ℝ] ℝ) := (EuclideanSpace.proj (0 : Fin 1)).prod 0

theorem zeroSection_eq (y : E1) :
    zeroSection y = ⟨(zeroSectionChart y).1, (zeroSectionChart y).2⟩ := rfl

theorem hasMFDerivAt_zeroSection (x : E1) :
    HasMFDerivAt 𝓘(ℝ, E1) cotangentModel zeroSection x zeroSectionChart :=
  hasMFDerivAt_of_chart zeroSection_eq zeroSectionChart.hasFDerivAt zeroSectionChart.continuous

/-- The linear isomorphism `(v, c) ↦ (v₀, c dx)`: in charts the zero section is `v ↦ (v, 0)`. -/
def zeroSectionEquiv : (E1 × ℝ) ≃L[ℝ] (ℝ × (ℝ →L[ℝ] ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.1 0, v.2 • ContinuousLinearMap.id ℝ ℝ)
      invFun := fun w => (EuclideanSpace.single 0 w.1, w.2 1)
      map_add' := fun v w => by ext <;> simp [add_smul]
      map_smul' := fun c v => by ext <;> simp [smul_smul]
      left_inv := fun v => by
        refine Prod.ext ?_ (by simp)
        ext i
        fin_cases i
        simp
      right_inv := fun w => by
        refine Prod.ext (by simp) (ContinuousLinearMap.ext_ring ?_)
        simp }

theorem isSmoothEmbedding_zeroSection :
    IsSmoothEmbedding 𝓘(ℝ, E1) cotangentModel ∞ zeroSection := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_, ?_⟩
  · refine IsImmersionAtOfComplement.mk_of_charts zeroSectionEquiv (chartAt E1 x)
      (chartAt _ (zeroSection x)) (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
    · intro y _
      simp [chartAt_cotangentBundle_source]
    · intro y _
      change extChartAt cotangentModel (zeroSection x)
        (zeroSection ((extChartAt 𝓘(ℝ, E1) x).symm y)) = _
      rw [extChartAt_cotangent_apply, extChartAt_model_space_eq_id]
      simp [zeroSection, zeroSectionEquiv]
      rfl
  · have hc : Continuous zeroSection := by
      have : zeroSection = (extChartAt cotangentModel (zeroSection 0)).symm ∘
          zeroSectionChart := by
        funext y
        rw [Function.comp_apply, extChartAt_cotangent_symm_apply]
        rfl
      rw [this]
      exact (continuous_extChartAt_cotangent_symm _).comp zeroSectionChart.continuous
    refine Function.LeftInverse.isEmbedding
      (f := fun q => (zeroSectionEquiv.symm (extChartAt cotangentModel (zeroSection 0) q)).1)
      (fun x => ?_) ?_ hc
    · change (zeroSectionEquiv.symm
        (extChartAt cotangentModel (zeroSection 0) (zeroSection x))).1 = x
      rw [extChartAt_cotangent_apply]
      change EuclideanSpace.single 0 (x 0) = x
      ext i
      fin_cases i
      simp
    · exact continuous_fst.comp (zeroSectionEquiv.symm.continuous.comp
        (continuous_extChartAt_cotangent _))

theorem isEmbeddedSubmanifold_zeroSection :
    IsEmbeddedSubmanifold 𝓘(ℝ, E1) cotangentModel zeroSection := by
  refine isEmbeddedSubmanifold_of_injective
    (contMDiff_of_chart zeroSection_eq zeroSectionChart.contDiff) (fun x => ?_)
    isSmoothEmbedding_zeroSection.2
  have key : Function.Injective zeroSectionChart := by
    intro v w h
    have h0 : v 0 = w 0 := congrArg Prod.fst h
    ext i
    fin_cases i
    exact h0
  rw [(hasMFDerivAt_zeroSection x).mfderiv]
  exact key

/-- `L_{ℝ,1}` (`Y = X = ℝ`, `m = 1`) is the zero section `{ξ = 0}` of `T*ℝ`. -/
theorem mem_standardLagrangian_id_one (p : CotangentBundle 𝓘(ℝ, ℝ) ℝ) :
    p ∈ standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (fun _ => (1 : ℝ)) ↔
      (p.2 : ℝ →L[ℝ] ℝ) = 0 := by
  have hd : ∀ x, mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun _ : ℝ => Real.log 1) x = 0 :=
    fun _ => mfderiv_const
  constructor
  · rintro ⟨-, a, -, h⟩
    refine ContinuousLinearMap.ext fun v => ?_
    have := h v
    rw [mfderiv_id] at this
    simp only [hd] at this
    change (p.2 : ℝ →L[ℝ] ℝ) v - (0 : ℝ) = 0 at this
    simpa using this
  · intro h
    refine ⟨zero_lt_one, p.proj, rfl, fun v => ?_⟩
    simp only [hd, h]
    change ((0 : ℝ →L[ℝ] ℝ) - 0) _ = (0 : ℝ)
    simp only [sub_zero]
    rfl

theorem range_zeroSection :
    range zeroSection = standardLagrangian 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (id : ℝ → ℝ) (fun _ => (1 : ℝ)) := by
  ext p
  rw [mem_standardLagrangian_id_one]
  constructor
  · rintro ⟨x, rfl⟩
    rfl
  · intro h
    obtain ⟨a, ξ⟩ := p
    refine ⟨EuclideanSpace.single 0 a, ?_⟩
    change (⟨(EuclideanSpace.single 0 a : E1) 0, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) = ⟨a, ξ⟩
    simp only at h
    rw [h]
    have key : ∀ b, b = a → (⟨b, 0⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) = ⟨a, 0⟩ := by
      rintro b rfl
      rfl
    exact key _ (by simp)

theorem isClosed_range_zeroSection : IsClosed (range zeroSection) := by
  have h : range zeroSection =
      {p | (extChartAt cotangentModel (zeroSection 0) p).2 = 0} := by
    ext p
    rw [range_zeroSection, mem_standardLagrangian_id_one]
    have e := extChartAt_cotangent_apply (zeroSection 0) p
    exact ⟨fun h => (congrArg Prod.snd e).trans h, fun h => (congrArg Prod.snd e).symm.trans h⟩
  rw [h]
  exact isClosed_eq (continuous_snd.comp (continuous_extChartAt_cotangent _)) continuous_const

/-- Perturbation parameters for two standard Lagrangians: dilation profiles on
`[log (1/4), log (1/3)]`, cutoff profiles on `[1, 3]`, dilation times `1/2`, levels `η = 1/2`,
geodesic times `δ = (1/2, 1/2)`. -/
def perturbationParametersTwo : ComplementaryLemmas.PerturbationParameters 1 where
  a _ := 1 / 4
  b _ := 1 / 3
  k _ := 1
  ℓ _ := 3
  s _ := 1 / 2
  η _ := 1 / 2
  δ _ := 1 / 2
  dilation _ := cutoffProfile _ _ (Real.log_lt_log (by norm_num) (by norm_num))
  cutoff _ := cutoffProfileOneThree
  a_pos _ := by norm_num
  a_lt_b _ := by norm_num
  k_pos _ := one_pos
  b_lt_η _ := by norm_num
  s_lt_one _ := one_half_lt_one

/-- Instance: good-position data for two standard Lagrangians `L_0, L_1` (`d = 1`): dilation
profiles on `[log (1/4), log (1/3)]`, cutoff profiles on `[1, 3]`, dilation times `1/2`,
levels `η = 1/2`, geodesic times `δ = (1/2, 1/2)` in the fringed set `(0, 1)²`. -/
def goodPositionDataTwo :
    GoodPositionData stdMetric stdGeodesicFlow (fun (_ : ZMod (1 + 1)) (_ : ℝ) => (1 : ℝ)) := by
  constructor
  all_goals first
    | exact isFringedSet_unitSquare
    | skip
  case toPerturbationParameters => exact perturbationParametersTwo
  case h => exact (1 / 2 : ℝ)
  case isDefiningFunction => exact fun _ => ⟨fun _ => zero_le_one, rfl, continuous_const⟩
  case contMDiffOn => exact fun _ => contMDiffOn_const
  case δ_mem =>
    show (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  case h_pos => exact one_half_pos
  case h_lt_k => exact fun _ => one_half_lt_one
  case length_lt_k =>
    intro i x _
    have h0 := covectorNorm_stdMetric_smul x 0
    rw [zero_smul, abs_zero] at h0
    rw [mfderiv_const, smul_zero]
    exact h0.trans_lt (one_pos : (0 : ℝ) < 1)
  case isNormalizedGeodesicFlow =>
    constructor
    case isRiemannianMetric => exact isRiemannianMetric_stdMetric
    case eq_self =>
      intro t p hp
      have h0 : (p.2 : ℝ →L[ℝ] ℝ) (1 : ℝ) = 0 :=
        congrArg (fun ξ : ℝ →L[ℝ] ℝ => ξ (1 : ℝ)) hp
      have key : ∀ b : ℝ, b = p.proj →
          (⟨b, (p.2 : ℝ →L[ℝ] ℝ)⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) = p := by
        rintro b rfl
        rfl
      refine key _ ?_
      rw [h0, zero_div, mul_zero, add_zero]
    case mem_hamiltonianFlow =>
      intro t p hp
      unfold ComplementaryLemmas.hamiltonianFlow
      refine ⟨fun s => stdGeodesicFlow s p, fun s _ => ?_, ?_, rfl⟩
      · exact (hasMFDerivAt_stdGeodesicFlow p s
          (hamiltonianVectorField_neg_covectorNorm (stdGeodesicFlow s p) hp)).hasMFDerivWithinAt
      · have key : ∀ b : ℝ, b = p.proj →
            (⟨b, (p.2 : ℝ →L[ℝ] ℝ)⟩ : CotangentBundle 𝓘(ℝ, ℝ) ℝ) = p := by
          rintro b rfl
          rfl
        refine key _ ?_
        rw [zero_mul, add_zero]
  case separates =>
    intro δ' _ i j _
    rw [Set.disjoint_left]
    rintro _ ⟨q, hq, -⟩ _
    unfold ComplementaryLemmas.boundaryAtInfinity at hq
    have hm := Filter.NeBot.mono
      (show Filter.NeBot (nhds q ⊓ Filter.map _ _) from hq) inf_le_right
    obtain ⟨p, hp1, hp2⟩ := (Filter.NeBot.of_map hm).nonempty_of_mem
      (Filter.inter_mem_inf (Filter.preimage_mem_comap (Filter.Ioi_mem_atTop (0 : ℝ)))
        (Filter.mem_principal_self _))
    have hp : (0 : ℝ) < CotangentSpace.covectorNorm (stdMetric p.proj) p.2 := hp1
    rw [covectorNorm_stdMetric_eq_zero p ((mem_standardLagrangian_id_one p).1 hp2)] at hp
    exact lt_irrefl _ hp
  case inter_subset =>
    rintro i j _ p ⟨hp, -⟩
    refine ⟨(one_half_lt_one : (1 / 2 : ℝ) < 1), (one_half_lt_one : (1 / 2 : ℝ) < 1), ?_⟩
    unfold perturbedStandardLagrangian at hp
    obtain ⟨r, ⟨q, hq, hr⟩, hp⟩ := hp
    have hq0 := (mem_standardLagrangian_id_one q).1 hq
    have hconst : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ x, f x = c) → ∀ x : ℝ,
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) f x : ℝ →L[ℝ] ℝ) = 0 := by
      intro f c h x
      obtain rfl : f = fun _ => c := funext h
      exact mfderiv_const
    have hd := hconst
      (variableDilationPotential (perturbationParametersTwo.dilation i) fun _ : ℝ => (1 : ℝ))
      (variableDilationPotential (perturbationParametersTwo.dilation i) (fun _ : ℝ => (1 : ℝ)) 0)
      (fun _ => rfl) q.proj
    have hr0 : (r.2 : ℝ →L[ℝ] ℝ) = 0 := by
      rw [← hr]
      simp only [variableDilationFlow]
      exact (congrArg₂ (fun a b : ℝ →L[ℝ] ℝ => a + perturbationParametersTwo.s i • b)
        hq0 hd).trans (by simp :
          (0 : ℝ →L[ℝ] ℝ) + perturbationParametersTwo.s i • (0 : ℝ →L[ℝ] ℝ) = 0)
    have hp0 : (p.2 : ℝ →L[ℝ] ℝ) = 0 := by
      rw [← hp]
      exact hr0
    exact (covectorNorm_stdMetric_eq_zero p hp0).trans_lt (one_half_pos : (0 : ℝ) < 1 / 2)

/-- The derivative of the zero section sends `e₀` to `(1, 0)`. -/
theorem mfderiv_zeroSection_single (x : E1) :
    mfderiv 𝓘(ℝ, E1) cotangentModel zeroSection x (EuclideanSpace.single 0 1) =
      ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) := by
  rw [(hasMFDerivAt_zeroSection x).mfderiv]
  show ((EuclideanSpace.proj (0 : Fin 1)).prod (0 : E1 →L[ℝ] (ℝ →L[ℝ] ℝ))
    (EuclideanSpace.single 0 1) : ℝ × (ℝ →L[ℝ] ℝ)) = (1, 0)
  simp

/-- The squared phase of the zero section for `η² = (dx - i dξ)²` is `1`. -/
theorem squaredPhaseFunction_zeroSection (x : E1) :
    squaredPhaseFunction cotangentModel 𝓘(ℝ, E1) etaSqCotangent zeroSection x = 1 := by
  change Circle.exp (Complex.arg (holCoord
    (mfderiv 𝓘(ℝ, E1) cotangentModel zeroSection x (EuclideanSpace.single 0 1)) ^ 2)) = 1
  rw [mfderiv_zeroSection_single, holCoord_apply]
  simp

/-- The grading `α̃ = 0` of the zero section. -/
def gradingZeroSection :
    Grading cotangentModel 𝓘(ℝ, E1) etaSqCotangent zeroSection where
  toFun _ := 0
  continuous_toFun := continuous_const
  exp_eq x := by simp [squaredPhaseFunction_zeroSection]

/-- `Cl(ℝ¹)` with the form `x²`. -/
abbrev Q1 : QuadraticForm ℝ (Fin 1 → ℝ) :=
  QuadraticMap.weightedSumSquares ℝ fun _ : Fin 1 => (1 : ℝ)

/-- `1 ∈ Pin⁺(1)` covers `1 ∈ O(1)`. -/
theorem pinPlusTwistedAd_one : pinPlusTwistedAd 1 1 = 1 := by
  let _inst : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  have hext : ∀ w, ExteriorAlgebra.ιInv (R := ℝ)
      (CliffordAlgebra.equivExterior Q1 (CliffordAlgebra.ι Q1 w)) = w := fun w => by
    rw [show CliffordAlgebra.equivExterior Q1 (CliffordAlgebra.ι Q1 w) =
        ExteriorAlgebra.ι ℝ w by
      simp [CliffordAlgebra.equivExterior, CliffordAlgebra.changeFormEquiv]]
    exact ExteriorAlgebra.ι_leftInverse w
  ext r s
  show ExteriorAlgebra.ιInv (R := ℝ) (CliffordAlgebra.equivExterior Q1
    (CliffordAlgebra.involute ((1 : Lorentz.pinPlusGroup 1) : (CliffordAlgebra Q1)ˣ).val *
      CliffordAlgebra.ι Q1 (Pi.single s 1) *
      ((1⁻¹ : Lorentz.pinPlusGroup 1) : (CliffordAlgebra Q1)ˣ).val)) r = _
  rw [inv_one, OneMemClass.coe_one, Units.val_one, map_one, one_mul, mul_one, hext]
  simp [Matrix.one_apply, Pi.single_apply]

/-- On the model space `ℝ¹` the tangent coordinate changes are `1`. -/
theorem tangentCoordMatrix_E1 (a b y : E1) :
    tangentCoordMatrix 𝓘(ℝ, E1) E1 (achart _ a) (achart _ b) y = 1 := by
  ext r s
  simp [tangentCoordMatrix, Matrix.one_apply]

attribute [local instance]
  Manifold.instTopologicalSpaceCliffordAlgebraRealForallFinWeightedSumSquaresOfNat_canon in
/-- The trivial pin structure of the zero section relative to `w ≡ 1`: one chart, frames `1`,
transitions `1 ∈ Pin⁺(1)`. -/
def relPinZeroSection : RelativePinStructure 𝓘(ℝ, E1) (oneCocycle _) zeroSection where
  U _ := univ
  isOpen_U _ := isOpen_univ
  mem_U _ := mem_univ _
  chart a := achart _ a
  U_subset _ := by simp [oneCocycle, chartAt_self_eq]
  frame _ _ := 1
  continuousOn_frame _ := continuousOn_const
  transition _ _ _ := 1
  continuousOn_transition _ _ := continuousOn_const
  twistedAd a b y _ _ := by
    rw [pinPlusTwistedAd_one, tangentCoordMatrix_E1, inv_one, Units.val_one, one_mul, mul_one]
  twisted_cocycle _ _ _ _ _ _ _ := by
    simp [oneCocycle]

/-- The zero section of `T*ℝ` as a brane: grading `0`, trivial pin structure. -/
def braneZeroSection :
    BraneStructure 𝓘(ℝ, E1) cotangentModel etaSqCotangent (oneCocycle _) zeroSection :=
  ⟨gradingZeroSection, relPinZeroSection⟩

/-- On a one-dimensional model space the tangent coordinate changes are `1`. -/
theorem tangentCoordMatrix_model {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E1 H)
    (a b y : H) : tangentCoordMatrix I H (achart H a) (achart H b) y = 1 := by
  have h : HasFDerivWithinAt ((I ∘ chartAt H b) ∘ (chartAt H a).symm ∘ I.symm)
      (ContinuousLinearMap.id ℝ E1) (range I) (I (chartAt H a y)) := by
    simp only [chartAt_self_eq]
    exact (hasFDerivWithinAt_id _ _).congr (fun z hz => I.right_inv hz)
      (I.right_inv (mem_range_self y))
  ext r s
  simp [tangentCoordMatrix, Matrix.one_apply]
  rw [h.fderivWithin (I.uniqueDiffOn _ (mem_range_self _))]
  simp

attribute [local instance]
  Manifold.instTopologicalSpaceCliffordAlgebraRealForallFinWeightedSumSquaresOfNat_canon in
/-- The trivial pin structure, relative to `w ≡ 1`, of a map from a one-dimensional model space. -/
def relPinModel {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E1 H)
    {X : Type} [TopologicalSpace X] (f : H → X) :
    RelativePinStructure I (oneCocycle X) f where
  U _ := univ
  isOpen_U _ := isOpen_univ
  mem_U _ := mem_univ _
  chart a := achart _ a
  U_subset _ := by simp [oneCocycle, chartAt_self_eq]
  frame _ _ := 1
  continuousOn_frame _ := continuousOn_const
  transition _ _ _ := 1
  continuousOn_transition _ _ := continuousOn_const
  twistedAd a b y _ _ := by
    rw [pinPlusTwistedAd_one, tangentCoordMatrix_model, inv_one, Units.val_one, one_mul, mul_one]
  twisted_cocycle _ _ _ _ _ _ _ := by
    simp [oneCocycle]

section ConstantLocalSystem

open CategoryTheory Limits TopologicalSpace Opposite

/-- The constant presheaf with value `V`. -/
abbrev constPresheaf (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) : X.Presheaf (ModuleCat.{0} ℚ) :=
  (Functor.const _).obj V

/-- The constant sheaf with value `V`. -/
abbrev constSheaf (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) : X.Sheaf (ModuleCat.{0} ℚ) :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℚ)).obj V

/-- On stalks, the unit of sheafification `V_pre,y ⟶ V_y`. -/
abbrev constStalkUnit (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) (y : X) :
    (constPresheaf X V).stalk y ⟶ (constSheaf X V).presheaf.stalk y :=
  (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} ℚ) y).map
    (toSheafify (Opens.grothendieckTopology X) (constPresheaf X V))

instance (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) (y : X) : IsIso (constStalkUnit X V y) :=
  TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y (ModuleCat.{0} ℚ) (constPresheaf X V)

/-- The stalk of the constant sheaf with value `V` is `V`. -/
def constSheafStalkIso (X : TopCat.{0}) (V : ModuleCat.{0} ℚ) (y : X) :
    (constSheaf X V).presheaf.stalk y ≅ V :=
  have : IsConnected (OpenNhds y)ᵒᵖ := IsFiltered.isConnected _
  (asIso (constStalkUnit X V y)).symm ≪≫
    colimit.isoColimitCocone ⟨constCocone _ V, isColimitConstCocone _ V⟩

/-- The restriction of a constant sheaf to an open `U` is constant. -/
theorem isConstant_sheafRestrict_constSheaf (X : TopCat.{0}) (U : Opens X)
    (V : ModuleCat.{0} ℚ) :
    (U.sheafRestrict.obj (constSheaf X V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology X) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := X)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{0} ℚ)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology X)).app
        ((Functor.const _).obj V)).symm

/-- The constant local system `ℚ_ℝ` on `ℝ`: stalks `ℚ`, constant on `⊤`. -/
def constLocalSystemReal : TopCat.LocalSystem ℚ (TopCat.of ℝ) where
  sheaf := constSheaf (TopCat.of ℝ) (ModuleCat.of ℚ ℚ)
  isLocallyConstant _ :=
    ⟨⊤, _root_.trivial, isConstant_sheafRestrict_constSheaf _ ⊤ (ModuleCat.of ℚ ℚ)⟩
  finiteDimensional_stalk x :=
    Module.Finite.equiv (constSheafStalkIso _ (ModuleCat.of ℚ ℚ) x).toLinearEquiv.symm

end ConstantLocalSystem

/-- The coordinate `ℝ ≅ ℝ¹`. -/
def coordinatesReal : ℝ ≃L[ℝ] E1 :=
  (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 1) ℝ).symm

/-- The zero section `ℝ → T*ℝ`, `y ↦ (y, 0)`. -/
def zeroSectionReal (y : ℝ) : CotangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨y, 0⟩

theorem hasMFDerivAt_zeroSectionReal (x : ℝ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).transContinuousLinearEquiv coordinatesReal) cotangentModel
      zeroSectionReal x
      ((coordinatesReal.symm : E1 →L[ℝ] ℝ).prod (0 : E1 →L[ℝ] (ℝ →L[ℝ] ℝ))) := by
  refine ⟨?_, ?_⟩
  · have hf : zeroSectionReal = (extChartAt cotangentModel (zeroSectionReal 0)).symm ∘
        fun y : ℝ => (y, (0 : ℝ →L[ℝ] ℝ)) := by
      funext y
      exact (extChartAt_cotangent_symm_apply _ (y, 0)).symm
    rw [hf]
    exact ((continuous_extChartAt_cotangent_symm _).comp (by fun_prop)).continuousAt
  · have hw : writtenInExtChartAt (𝓘(ℝ, ℝ).transContinuousLinearEquiv coordinatesReal)
        cotangentModel x zeroSectionReal =
        ((coordinatesReal.symm : E1 →L[ℝ] ℝ).prod (0 : E1 →L[ℝ] (ℝ →L[ℝ] ℝ))) := by
      funext v
      rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply,
        extChartAt_cotangent_apply]
      rfl
    rw [hw]
    exact (ContinuousLinearMap.hasFDerivAt _).hasFDerivWithinAt

theorem squaredPhaseFunction_zeroSectionReal (x : ℝ) :
    squaredPhaseFunction cotangentModel (𝓘(ℝ, ℝ).transContinuousLinearEquiv coordinatesReal)
      etaSqCotangent zeroSectionReal x = 1 := by
  have hm : mfderiv (𝓘(ℝ, ℝ).transContinuousLinearEquiv coordinatesReal) cotangentModel
      zeroSectionReal x (EuclideanSpace.single 0 1) = ((1 : ℝ), (0 : ℝ →L[ℝ] ℝ)) := by
    rw [(hasMFDerivAt_zeroSectionReal x).mfderiv]
    refine Prod.ext ?_ rfl
    change (EuclideanSpace.single 0 1 : E1) 0 = (1 : ℝ)
    simp
  change Circle.exp (Complex.arg (holCoord
    (mfderiv (𝓘(ℝ, ℝ).transContinuousLinearEquiv coordinatesReal) cotangentModel
      zeroSectionReal x (EuclideanSpace.single 0 1)) ^ 2)) = 1
  rw [hm, holCoord_apply]
  simp

theorem cxStr_symplectic (u v : ℝ × (ℝ →L[ℝ] ℝ)) :
    (cxStr u).1 * (cxStr v).2 1 - (cxStr v).1 * (cxStr u).2 1 = u.1 * v.2 1 - v.1 * u.2 1 := by
  change u.2 1 * -(v.1 * 1) - v.2 1 * -(u.1 * 1) = _
  ring

theorem cxStr_pos (u : ℝ × (ℝ →L[ℝ] ℝ)) (hu : u ≠ 0) :
    0 < (cxStr u).1 * u.2 1 - u.1 * (cxStr u).2 1 := by
  change 0 < u.2 1 * u.2 1 - u.1 * -(u.1 * 1)
  rcases eq_or_ne u.1 0 with h | h
  · have h' : u.2 1 ≠ 0 := fun h' => hu (Prod.ext h (ContinuousLinearMap.ext_ring h'))
    nlinarith [mul_self_pos.2 h', mul_self_nonneg u.1]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (u.2 1)]

/-- The background of `T*ℝ`: `η² = (dx - i dξ)²` and the trivial cocycle `w ≡ 1`. -/
def braneBackgroundReal : ComplementaryLemmas.BraneBackground 𝓘(ℝ, ℝ) ℝ 1 := by
  constructor
  all_goals first
    | exact etaSqCotangent
    | exact oneCocycle _
    | skip
  case coordinates => exact coordinatesReal
  case pin => exact relPinModel _ _
  case squaredPhase_zeroSection => exact squaredPhaseFunction_zeroSectionReal
  case compatible =>
    intro p u v
    exact ⟨(cotangentSymplecticForm_apply p (cxStr u) (cxStr v)).trans
        ((cxStr_symplectic v u).trans (cotangentSymplecticForm_apply p u v).symm),
      fun hu => (cxStr_pos u hu).trans_eq (cotangentSymplecticForm_apply p u (cxStr u)).symm⟩

/-- The fibre `ℝ¹ → T*ℝ`, `y ↦ (0, y dx)`. -/
def fibre (y : E1) : CotangentBundle 𝓘(ℝ, ℝ) ℝ := ⟨0, y 0 • ContinuousLinearMap.id ℝ ℝ⟩

/-- The fibre read in the chart of `T*ℝ`. -/
def fibreChart : E1 →L[ℝ] ℝ × (ℝ →L[ℝ] ℝ) :=
  (0 : E1 →L[ℝ] ℝ).prod
    ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))

theorem fibre_eq (y : E1) : fibre y = ⟨(fibreChart y).1, (fibreChart y).2⟩ := rfl

theorem hasMFDerivAt_fibre (x : E1) :
    HasMFDerivAt 𝓘(ℝ, E1) cotangentModel fibre x fibreChart :=
  hasMFDerivAt_of_chart fibre_eq fibreChart.hasFDerivAt fibreChart.continuous

/-- The linear isomorphism `(v, c) ↦ (c, v₀ dx)`: in charts the fibre is `v ↦ (v, 0)`. -/
def fibreEquiv : (E1 × ℝ) ≃L[ℝ] (ℝ × (ℝ →L[ℝ] ℝ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (v.2, v.1 0 • ContinuousLinearMap.id ℝ ℝ)
      invFun := fun w => (EuclideanSpace.single 0 (w.2 1), w.1)
      map_add' := fun v w => by ext <;> simp [add_smul]
      map_smul' := fun c v => by ext <;> simp [smul_smul]
      left_inv := fun v => by
        refine Prod.ext ?_ rfl
        ext i
        fin_cases i
        simp
      right_inv := fun w => by
        refine Prod.ext rfl (ContinuousLinearMap.ext_ring ?_)
        simp }

theorem isSmoothEmbedding_fibre :
    IsSmoothEmbedding 𝓘(ℝ, E1) cotangentModel ∞ fibre := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_, ?_⟩
  · refine IsImmersionAtOfComplement.mk_of_charts fibreEquiv (chartAt E1 x)
      (chartAt _ (fibre x)) (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
    · intro y _
      simp [chartAt_cotangentBundle_source]
    · intro y _
      change extChartAt cotangentModel (fibre x)
        (fibre ((extChartAt 𝓘(ℝ, E1) x).symm y)) = _
      rw [extChartAt_cotangent_apply, extChartAt_model_space_eq_id]
      rfl
  · have hc : Continuous fibre := by
      have : fibre = (extChartAt cotangentModel (fibre 0)).symm ∘ fibreChart := by
        funext y
        rw [Function.comp_apply, extChartAt_cotangent_symm_apply]
        rfl
      rw [this]
      exact (continuous_extChartAt_cotangent_symm _).comp fibreChart.continuous
    refine Function.LeftInverse.isEmbedding
      (f := fun q => (fibreEquiv.symm (extChartAt cotangentModel (fibre 0) q)).1)
      (fun x => ?_) ?_ hc
    · change (fibreEquiv.symm (extChartAt cotangentModel (fibre 0) (fibre x))).1 = x
      rw [extChartAt_cotangent_apply]
      change EuclideanSpace.single 0 (x 0 * 1) = x
      ext i
      fin_cases i
      simp
    · exact continuous_fst.comp (fibreEquiv.symm.continuous.comp
        (continuous_extChartAt_cotangent _))

/-- The translated fibre `ℝ¹ → T*ℝ`, `y ↦ (t, y dx)`. -/
def translateFibre (t : ℝ) (y : E1) : CotangentBundle 𝓘(ℝ, ℝ) ℝ :=
  ⟨t, y 0 • ContinuousLinearMap.id ℝ ℝ⟩

theorem isClosed_range_translateFibre (t : ℝ) : IsClosed (range (translateFibre t)) := by
  have h : range (translateFibre t) = {p | (extChartAt cotangentModel (fibre 0) p).1 = t} := by
    ext p
    have e := congrArg Prod.fst (extChartAt_cotangent_apply (fibre 0) p)
    constructor
    · rintro ⟨x, rfl⟩
      exact e
    · intro h
      have h0 : p.proj = t := e.symm.trans h
      clear e h
      obtain ⟨a, ξ⟩ := p
      change a = t at h0
      subst h0
      refine ⟨EuclideanSpace.single 0 ((ξ : ℝ →L[ℝ] ℝ) (1 : ℝ)), ?_⟩
      unfold translateFibre
      congr 1
      refine ContinuousLinearMap.ext_ring ?_
      change (EuclideanSpace.single 0 ((ξ : ℝ →L[ℝ] ℝ) (1 : ℝ)) : E1) 0 * (1 : ℝ) =
        (ξ : ℝ →L[ℝ] ℝ) (1 : ℝ)
      simp
  rw [h]
  exact isClosed_eq (continuous_fst.comp (continuous_extChartAt_cotangent _)) continuous_const

theorem isClosed_range_fibre : IsClosed (range fibre) :=
  isClosed_range_translateFibre 0

/-- The derivative of the fibre sends `e₀` to `(0, dx)`. -/
theorem mfderiv_fibre_single (x : E1) :
    mfderiv 𝓘(ℝ, E1) cotangentModel fibre x (EuclideanSpace.single 0 1) =
      ((0 : ℝ), ContinuousLinearMap.id ℝ ℝ) := by
  rw [(hasMFDerivAt_fibre x).mfderiv]
  refine Prod.ext rfl (ContinuousLinearMap.ext_ring ?_)
  change (EuclideanSpace.single 0 1 : E1) 0 * (1 : ℝ) = 1
  simp

/-- The squared phase of the fibre for `η² = (dx - i dξ)²` is `-1`. -/
theorem squaredPhaseFunction_fibre (x : E1) :
    squaredPhaseFunction cotangentModel 𝓘(ℝ, E1) etaSqCotangent fibre x =
      Circle.exp Real.pi := by
  change Circle.exp (Complex.arg (holCoord
    (mfderiv 𝓘(ℝ, E1) cotangentModel fibre x (EuclideanSpace.single 0 1)) ^ 2)) = _
  rw [mfderiv_fibre_single, holCoord_apply]
  simp

/-- The constant grading of the fibre. -/
def gradingFibre : Grading cotangentModel 𝓘(ℝ, E1) etaSqCotangent fibre where
  toFun _ := 1 / 2
  continuous_toFun := continuous_const
  exp_eq x := by
    rw [squaredPhaseFunction_fibre]
    congr 1
    ring

/-- The fibre with its brane structure: constant grading, trivial pin structure. -/
def braneFibre :
    BraneStructure 𝓘(ℝ, E1) cotangentModel etaSqCotangent (oneCocycle _) fibre :=
  ⟨gradingFibre, relPinModel _ _⟩

theorem hasMFDerivAt_translateFibre (t : ℝ) (x : E1) :
    HasMFDerivAt 𝓘(ℝ, E1) cotangentModel (translateFibre t) x fibreChart :=
  hasMFDerivAt_of_chart (g := fun y => (t, (fibreChart y).2)) (fun _ => rfl)
    ((hasFDerivAt_const t x).prodMk (ContinuousLinearMap.hasFDerivAt
      ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))))
    (continuous_const.prodMk (continuous_snd.comp fibreChart.continuous))

theorem continuous_translateFibre :
    Continuous fun q : ℝ × E1 => translateFibre q.1 q.2 := by
  have : (fun q : ℝ × E1 => translateFibre q.1 q.2) =
      (extChartAt cotangentModel (fibre 0)).symm ∘
        fun q : ℝ × E1 => (q.1, (fibreChart q.2).2) := by
    funext q
    rw [Function.comp_apply, extChartAt_cotangent_symm_apply]
    rfl
  rw [this]
  exact (continuous_extChartAt_cotangent_symm _).comp
    (continuous_fst.prodMk (continuous_snd.comp (fibreChart.continuous.comp continuous_snd)))

theorem fibreEquiv_symm_translateFibre (t : ℝ) (y : E1) :
    (fibreEquiv.symm (extChartAt cotangentModel (fibre 0) (translateFibre t y))).1 = y := by
  rw [extChartAt_cotangent_apply]
  change EuclideanSpace.single 0 (y 0 * 1) = y
  ext i
  fin_cases i
  simp

theorem isEmbeddedSubmanifold_translateFibre (t : ℝ) :
    IsEmbeddedSubmanifold 𝓘(ℝ, E1) cotangentModel (translateFibre t) := by
  refine isEmbeddedSubmanifold_of_injective
    (contMDiff_of_chart (g := fun y => (t, (fibreChart y).2)) (fun _ => rfl)
      (contDiff_const.prodMk (contDiff_snd.comp fibreChart.contDiff))) (fun x => ?_) ?_
  · have key : Function.Injective fibreChart := by
      intro v w h
      have h0 : v 0 * 1 = w 0 * 1 :=
        congrArg (fun q : ℝ × (ℝ →L[ℝ] ℝ) => q.2 (1 : ℝ)) h
      rw [mul_one, mul_one] at h0
      ext i
      fin_cases i
      exact h0
    rw [(hasMFDerivAt_translateFibre t x).mfderiv]
    exact key
  · exact Function.LeftInverse.isEmbedding
      (f := fun q => (fibreEquiv.symm (extChartAt cotangentModel (fibre 0) q)).1)
      (fun y => fibreEquiv_symm_translateFibre t y)
      (continuous_fst.comp (fibreEquiv.symm.continuous.comp (continuous_extChartAt_cotangent _)))
      (continuous_translateFibre.comp (continuous_const.prodMk continuous_id))

theorem squaredPhaseFunction_translateFibre (t : ℝ) (x : E1) :
    squaredPhaseFunction cotangentModel 𝓘(ℝ, E1) etaSqCotangent (translateFibre t) x =
      Circle.exp Real.pi := by
  rw [← squaredPhaseFunction_fibre x]
  change Circle.exp (Complex.arg (holCoord
      (mfderiv 𝓘(ℝ, E1) cotangentModel (translateFibre t) x (EuclideanSpace.single 0 1)) ^ 2)) =
    Circle.exp (Complex.arg (holCoord
      (mfderiv 𝓘(ℝ, E1) cotangentModel fibre x (EuclideanSpace.single 0 1)) ^ 2))
  rw [(hasMFDerivAt_translateFibre t x).mfderiv, (hasMFDerivAt_fibre x).mfderiv]
  rfl

/-- The translated fibre with its brane structure: constant grading, trivial pin structure. -/
def braneTranslateFibre (t : ℝ) :
    BraneStructure 𝓘(ℝ, E1) cotangentModel etaSqCotangent (oneCocycle _) (translateFibre t) :=
  ⟨{ toFun := fun _ => 1 / 2
     continuous_toFun := continuous_const
     exp_eq := fun x => by
      rw [squaredPhaseFunction_translateFibre]
      congr 1
      ring }, relPinModel _ _⟩

theorem finrank_cotangentModel :
    Module.finrank ℝ (ℝ × (ℝ →L[ℝ] ℝ)) = 2 * Module.finrank ℝ E1 := by
  rw [Module.finrank_prod, ← (ContinuousLinearMap.toSpanSingletonLE ℝ ℝ ℝ).finrank_eq]
  simp

/-- The fibre `{(t, ξ)}` of `T*ℝ` as a brane. -/
def translateBrane (t : ℝ) : ComplementaryLemmas.LagrangianBrane braneBackgroundReal 𝓘(ℝ, E1) E1 where
  toFun := translateFibre t
  isLagrangianEmbedding := by
    refine ⟨isEmbeddedSubmanifold_translateFibre t, finrank_cotangentModel, fun y v w => ?_⟩
    rw [(hasMFDerivAt_translateFibre t y).mfderiv]
    refine (cotangentSymplecticForm_apply (translateFibre t y) (fibreChart v)
      (fibreChart w)).trans ?_
    change (0 : ℝ) * _ - 0 * _ = 0
    simp
  isClosed_range := isClosed_range_translateFibre t
  brane := braneTranslateFibre t

/-- The fibre `{(0, ξ)}` of `T*ℝ`, the closed Lagrangian containing the half-fibre
`{(0, ξ) | ξ > 0}`, as a brane. -/
def halfFibreBrane : ComplementaryLemmas.LagrangianBrane braneBackgroundReal 𝓘(ℝ, E1) E1 where
  toFun := fibre
  isLagrangianEmbedding := (translateBrane 0).isLagrangianEmbedding
  isClosed_range := isClosed_range_fibre
  brane := braneFibre

/-- The linear isomorphism `((a, v), c) ↦ ((a, v₀ dx), a + c)`. -/
def translateFibreEquiv : ((ℝ × E1) × ℝ) ≃L[ℝ] ((ℝ × (ℝ →L[ℝ] ℝ)) × ℝ) :=
  (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr coordinatesReal.symm).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℝ)).trans translateEquiv

/-- `(t, y) ↦ ((t, y dx), t)` is a smooth embedding `ℝ × ℝ¹ → T*ℝ × ℝ`. -/
theorem isSmoothEmbedding_translateFibre :
    IsSmoothEmbedding (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E1))
      ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ →L[ℝ] ℝ)).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × E1 => (translateFibre q.1 q.2, q.1)) := by
  refine ⟨IsImmersionOfComplement.isImmersion (F := ℝ) fun x => ?_, ?_⟩
  · refine IsImmersionAtOfComplement.mk_of_charts translateFibreEquiv (chartAt _ x)
      (chartAt _ (translateFibre x.1 x.2, x.1)) (mem_chart_source _ _) (mem_chart_source _ _)
      (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _) ?_ ?_
    · intro q _
      simp [prodChartedSpace_chartAt, chartAt_cotangentBundle_source, chartAt_self_eq]
    · rintro ⟨t, y⟩ _
      refine Prod.ext ?_ ?_
      · exact extChartAt_cotangent_apply (translateFibre x.1 x.2) (translateFibre t y)
      · exact (add_zero t).symm
  · exact Function.LeftInverse.isEmbedding
      (f := fun w : CotangentBundle 𝓘(ℝ, ℝ) ℝ × ℝ =>
        (w.2, (fibreEquiv.symm (extChartAt cotangentModel (fibre 0) w.1)).1))
      (fun q => Prod.ext rfl (fibreEquiv_symm_translateFibre q.1 q.2))
      (continuous_snd.prodMk (continuous_fst.comp (fibreEquiv.symm.continuous.comp
        ((continuous_extChartAt_cotangent _).comp continuous_fst))))
      (continuous_translateFibre.prodMk continuous_fst)

attribute [local instance]
  Manifold.instTopologicalSpaceCliffordAlgebraRealForallFinWeightedSumSquaresOfNat_canon in
/-- The trivial pin structure of the family of translated fibres. -/
def relPinTranslateFibre : ComplementaryLemmas.RelativePinFamily 𝓘(ℝ, E1)
    (oneCocycle (CotangentBundle 𝓘(ℝ, ℝ) ℝ)) translateFibre := by
  first
    | exact
        { U := fun _ => univ
          isOpen_U := fun _ => isOpen_univ
          mem_U := fun _ => mem_univ _
          chart := fun a => achart _ a.2
          U_subset := fun _ => by simp [oneCocycle, chartAt_self_eq]
          frame := fun _ _ => 1
          continuousOn_frame := fun _ => continuousOn_const
          transition := fun _ _ _ => 1
          continuousOn_transition := fun _ _ => continuousOn_const
          twistedAd := fun a b y _ _ => by
            rw [pinPlusTwistedAd_one, tangentCoordMatrix_E1, inv_one, Units.val_one, one_mul,
              mul_one]
          twisted_cocycle := fun _ _ _ _ _ _ _ => by simp [oneCocycle] }
    | constructor

theorem abs_apply_zero_eq_norm (y : E1) : |y 0| = ‖y‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- `(t, y) ↦ (t, |y|)` is proper over `ℝ × (r, ∞)`. -/
theorem isProperMap_of_eq_norm {N : ℝ × E1 → ℝ} (hN : ∀ q, N q = ‖q.2‖) (r : ℝ) :
    IsProperMap fun q : {q : ℝ × E1 // r < N q} => (q.1.1, (⟨N q.1, q.2⟩ : Ioi r)) := by
  obtain rfl : N = fun q => ‖q.2‖ := funext hN
  refine isProperMap_iff_ultrafilter_of_t2.2
    ⟨(continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_norm.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk _),
      fun 𝒰 y h => ?_⟩
  have h1 : Filter.Tendsto (fun q : {q : ℝ × E1 // r < ‖q.2‖} => q.1.1) (𝒰 : Filter _)
      (nhds y.1) := (continuous_fst.tendsto y).comp h
  have h2 : Filter.Tendsto (fun q : {q : ℝ × E1 // r < ‖q.2‖} => ‖q.1.2‖) (𝒰 : Filter _)
      (nhds (y.2 : ℝ)) := ((continuous_subtype_val.comp continuous_snd).tendsto y).comp h
  have hK : (Subtype.val : {q : ℝ × E1 // r < ‖q.2‖} → ℝ × E1) ⁻¹'
      (Metric.closedBall y.1 1 ×ˢ Metric.closedBall (0 : E1) ((y.2 : ℝ) + 1)) ∈
        (𝒰 : Filter _) :=
    Filter.mem_of_superset (Filter.inter_mem (h1 (Metric.closedBall_mem_nhds _ one_pos))
      (h2 (Iic_mem_nhds (lt_add_one _))))
      (fun q hq => ⟨hq.1, mem_closedBall_zero_iff.2 hq.2⟩)
  obtain ⟨x, -, hx⟩ := ((isCompact_closedBall y.1 1).prod
    (isCompact_closedBall (0 : E1) ((y.2 : ℝ) + 1))).ultrafilter_le_nhds'
      (𝒰.map Subtype.val) hK
  have hx' : Filter.Tendsto (Subtype.val : {q : ℝ × E1 // r < ‖q.2‖} → ℝ × E1)
      (𝒰 : Filter _) (nhds x) := hx
  have e : ‖x.2‖ = (y.2 : ℝ) :=
    tendsto_nhds_unique (((continuous_norm.comp continuous_snd).tendsto x).comp hx') h2
  refine ⟨⟨x, ?_⟩, ?_⟩
  · change r < ‖x.2‖
    rw [e]
    exact y.2.2
  · rw [nhds_subtype_eq_comap]
    exact Filter.tendsto_iff_comap.1 hx'

/-- `(t, y) ↦ (t, |y dx|)` is a submersion where `|y dx| > 1`. -/
theorem surjective_mfderiv_translateFibre (q : ℝ × E1)
    (hq : 1 < CotangentSpace.covectorNorm (stdMetric (translateFibre q.1 q.2).proj)
      (translateFibre q.1 q.2).2) :
    Function.Surjective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E1)) 𝓘(ℝ, ℝ × ℝ)
      (fun q' : ℝ × E1 => (q'.1, CotangentSpace.covectorNorm
        (stdMetric (translateFibre q'.1 q'.2).proj) (translateFibre q'.1 q'.2).2)) q) := by
  have hf : (fun q' : ℝ × E1 => (q'.1, CotangentSpace.covectorNorm
      (stdMetric (translateFibre q'.1 q'.2).proj) (translateFibre q'.1 q'.2).2)) =
      fun q' : ℝ × E1 => (q'.1, |q'.2 0|) :=
    funext fun q' => Prod.ext rfl (covectorNorm_stdMetric_smul q'.1 (q'.2 0))
  have hq' : (1 : ℝ) < |q.2 0| := hq.trans_eq (covectorNorm_stdMetric_smul q.1 (q.2 0))
  have hne : q.2 0 ≠ 0 := by
    intro h
    rw [h, abs_zero] at hq'
    linarith
  obtain ⟨c, hc, hev⟩ : ∃ c : ℝ, c ≠ 0 ∧ ∀ᶠ z in nhds (q.2 0), |z| = c * z := by
    rcases lt_or_gt_of_ne hne with h | h
    · refine ⟨-1, by norm_num, Filter.mem_of_superset (Iio_mem_nhds h) fun z hz => ?_⟩
      change |z| = -1 * z
      rw [abs_of_neg hz]
      ring
    · refine ⟨1, one_ne_zero, Filter.mem_of_superset (Ioi_mem_nhds h) fun z hz => ?_⟩
      change |z| = 1 * z
      rw [abs_of_pos hz]
      ring
  let P : ℝ × E1 →L[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).comp (ContinuousLinearMap.snd ℝ ℝ E1)
  have hP : HasFDerivAt (fun q' : ℝ × E1 => |q'.2 0|) (c • P) q :=
    (c • P).hasFDerivAt.congr_of_eventuallyEq ((P.continuous.tendsto q).eventually hev)
  have hd : HasFDerivAt (fun q' : ℝ × E1 => (q'.1, |q'.2 0|))
      ((ContinuousLinearMap.fst ℝ ℝ E1).prod (c • P)) q := hasFDerivAt_fst.prodMk hP
  have hm : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E1)) 𝓘(ℝ, ℝ × ℝ)
      (fun q' : ℝ × E1 => (q'.1, |q'.2 0|)) q
      ((ContinuousLinearMap.fst ℝ ℝ E1).prod (c • P)) :=
    ⟨hd.continuousAt, hd.hasFDerivWithinAt⟩
  have hs : Function.Surjective ((ContinuousLinearMap.fst ℝ ℝ E1).prod (c • P)) := by
    intro w
    refine ⟨(w.1, EuclideanSpace.single 0 (w.2 / c)), Prod.ext rfl ?_⟩
    change c * (EuclideanSpace.single 0 (w.2 / c) : E1) 0 = w.2
    rw [show (EuclideanSpace.single 0 (w.2 / c) : E1) 0 = w.2 / c by simp]
    field_simp
  rw [hf, hm.mfderiv]
  exact hs

/-- Instance: the translation `L_t = φ_t(L)`, `φ_t(x, ξ) = (x + t, ξ)` the flow of `H(x, ξ) = ξ`, of
the fibre `L = {(0, ξ)}` of `T*ℝ` (standard metric). -/
def translateHalfFibre : BranePerturbation stdMetric halfFibreBrane where
  isRiemannianMetric := isRiemannianMetric_stdMetric
  member := translateBrane
  member_zero := rfl
  isSmoothEmbedding := isSmoothEmbedding_translateFibre
  continuous_grading := (continuous_const : Continuous fun _ : ℝ × E1 => (1 / 2 : ℝ))
  pin := relPinTranslateFibre
  restrict_pin _ := rfl
  r := 1
  r_pos := one_pos
  isProperMap := isProperMap_of_eq_norm
    (N := fun q => CotangentSpace.covectorNorm (stdMetric (translateFibre q.1 q.2).proj)
      (translateFibre q.1 q.2).2)
    (fun q => (covectorNorm_stdMetric_smul q.1 (q.2 0)).trans (abs_apply_zero_eq_norm q.2)) 1
  surjective_mfderiv := surjective_mfderiv_translateFibre

/-- The zero section of `T*ℝ` as a Lagrangian brane. -/
def zeroSectionBrane : ComplementaryLemmas.LagrangianBrane braneBackgroundReal 𝓘(ℝ, E1) E1 where
  toFun := zeroSection
  isLagrangianEmbedding := by
    refine ⟨isEmbeddedSubmanifold_zeroSection, finrank_cotangentModel, fun y v w => ?_⟩
    rw [(hasMFDerivAt_zeroSection y).mfderiv]
    refine (cotangentSymplecticForm_apply (zeroSection y) (zeroSectionChart v)
      (zeroSectionChart w)).trans ?_
    change _ * (0 : ℝ) - _ * (0 : ℝ) = 0
    simp
  isClosed_range := isClosed_range_zeroSection
  brane := braneZeroSection

/-- Instance: the standard brane `L_{ℝ,1} = T*_ℝℝ` of `Y = X = ℝ` (`j = id`, `m = 1`, `∂Y = ∅`):
the zero section `ℝ¹ → T*ℝ`, with `η² = (dx - i dξ)²` (`T*ℝ ≅ ℂ`), grading `0`, the trivial
background cocycle `w ≡ 1` and pin structure, and the constant local system `ℚ_ℝ`. -/
def standardBraneZeroSection :
    StandardBrane 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℚ (id : ℝ → ℝ) (fun _ => (1 : ℝ)) braneBackgroundReal
      𝓘(ℝ, E1) E1 where
  toLagrangianBrane := zeroSectionBrane
  isSmoothEmbedding_j := IsSmoothEmbedding.id
  isDefiningFunction := ⟨fun _ => zero_le_one, by ext x; simp, continuous_const⟩
  contMDiffOn := contMDiffOn_const
  range_eq := range_zeroSection
  localSystem := constLocalSystemReal

end RT.Witnesses.Geometry.Manifold.Symplectic.StandardLagrangian
