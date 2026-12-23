/-
Tests for isometric charts in hyperbolic space.
-/
import Canon.Published.Hyperbolic.IsometricChart
import Canon.Lemmas.Riemannian.Geometrisation.MetricComap
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-!
# Tests for isometric charts in hyperbolic space

* The identity of hyperbolic space is an isometric chart, and so is the restriction of an isometric
  chart to an open subset.
* The hyperbola `t ↦ (sinh t, cosh t)` is an isometric chart of the whole Euclidean line.
* A diffeomorphism from the whole manifold onto hyperbolic space is an isometric chart exactly when
  it is an isometry.
* Two isometric charts differ by an isometry between open subsets of hyperbolic space.
* A manifold that is covered by isometric charts has constant sectional curvature `-1`, and its
  metric is determined by these charts.
* Euclidean space of dimension at least two has no isometric chart around any point.
-/

noncomputable section

namespace Published.Hyperbolic

namespace IsometricChartSanity

open scoped Manifold ContDiff Topology
open Bundle Riemannian
open AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {φ ψ : OpenPartialHomeomorph M (SpaceForm.model .neg n).carrier}

/-- The metric of hyperbolic space as a smooth metric on its tangent bundle. -/
def modelMetric (n : ℕ) : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : (SpaceForm.model .neg n).carrier => TangentSpace (𝓡 n) x) :=
  LocalModels.metric (SpaceForm.isLocalMetric_hyperbolic (n := n))

/-- The inner products of `modelMetric` are those of hyperbolic space. -/
theorem modelMetric_inner (p : (SpaceForm.model .neg n).carrier) :
    (modelMetric n).inner p = (SpaceForm.model .neg n).metric p :=
  (SpaceForm.hyperbolicMetric_eq p).symm

/-- Example. The identity of hyperbolic space is an isometric chart. -/
theorem isIsometricChart_refl :
    IsIsometricChart (modelMetric n) (OpenPartialHomeomorph.refl _) where
  contMDiffOn := contMDiffOn_id
  contMDiffOn_symm := contMDiffOn_id
  metric_mfderiv p _ v w := by
    rw [modelMetric_inner]
    have h : mfderiv (𝓡 n) (𝓡 n) (OpenPartialHomeomorph.refl (SpaceForm.model .neg n).carrier) p =
        ContinuousLinearMap.id ℝ _ := mfderiv_id
    rw [h]
    rfl

/-- Property. A diffeomorphism from the whole manifold onto hyperbolic space is an isometric chart if
and only if it is an isometry of Riemannian manifolds. -/
theorem isIsometricChart_iff_isIsometry (f : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ (SpaceForm.model .neg n).carrier) :
    IsIsometricChart g f.toHomeomorph.toOpenPartialHomeomorph ↔ IsIsometry g (modelMetric n) f := by
  refine ⟨fun h x v w => ?_, fun h => ⟨f.contMDiff.contMDiffOn, f.symm.contMDiff.contMDiffOn,
    fun x _ v w => ?_⟩⟩
  · rw [modelMetric_inner]
    exact h.metric_mfderiv x (Set.mem_univ x) v w
  · have := h x v w
    rw [modelMetric_inner] at this
    exact this

/-- Property. The restriction of an isometric chart to an open subset is an isometric chart. -/
theorem isIsometricChart_restrOpen (h : IsIsometricChart g φ) {U : Set M} (hU : IsOpen U) :
    IsIsometricChart g (φ.restrOpen U hU) where
  contMDiffOn := h.contMDiffOn.mono Set.inter_subset_left
  contMDiffOn_symm := h.contMDiffOn_symm.mono Set.inter_subset_left
  metric_mfderiv x hx := h.metric_mfderiv x hx.1

/-- Property. At the points of an isometric chart the metric is determined by the chart. -/
theorem inner_eq_of_isIsometricChart
    {g' : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)}
    (h : IsIsometricChart g φ) (h' : IsIsometricChart g' φ) {x : M} (hx : x ∈ φ.source)
    (v w : TangentSpace (𝓡 n) x) : g.inner x v w = g'.inner x v w :=
  (h.metric_mfderiv x hx v w).symm.trans (h'.metric_mfderiv x hx v w)

/-- In the chart of the atlas of hyperbolic space its metric is a metric in coordinates. -/
theorem isMetricOn_model : IsMetricOn
    (chartMetric (fun p : SpaceForm.upperSheet n => SpaceForm.hyperbolicMetric p)
      (SpaceForm.centralChart n)) (SpaceForm.centralChart n).target := by
  have h : (fun p : SpaceForm.upperSheet n => SpaceForm.hyperbolicMetric p) =
      (modelMetric n).inner := funext SpaceForm.hyperbolicMetric_eq
  rw [h]
  exact isMetricOn_chartMetric (modelMetric n) (chart_mem_atlas (EuclideanSpace ℝ (Fin n))
    (⟨SpaceForm.sheetParam 0, SpaceForm.sheetParam_mem (by simp)⟩ : SpaceForm.upperSheet n))

/-- Property. At the points of an isometric chart all sectional curvatures are `-1`. -/
theorem sectionalCurvature_eq (h : IsIsometricChart g φ)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {y : EuclideanSpace ℝ (Fin n)}
    (hy : y ∈ e.target) (hx : e.symm y ∈ φ.source) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric g.inner e) y u v = -1 := by
  have he' : SpaceForm.centralChart n ∈ atlas (EuclideanSpace ℝ (Fin n)) (SpaceForm.upperSheet n) :=
    chart_mem_atlas (EuclideanSpace ℝ (Fin n))
      (⟨SpaceForm.sheetParam 0, SpaceForm.sheetParam_mem (by simp)⟩ : SpaceForm.upperSheet n)
  obtain ⟨hτ, hp⟩ := pullsBackNear_chartMetric_comap g.inner
    (fun p : SpaceForm.upperSheet n => SpaceForm.hyperbolicMetric p) he he' hy (Set.mem_univ _)
    φ.open_source hx h.contMDiffOn fun x hx v w => (h.metric_mfderiv x hx v w).symm
  have hy' : (SpaceForm.centralChart n ∘ φ ∘ e.symm) y ∈ (SpaceForm.centralChart n).target :=
    (SpaceForm.centralChart n).map_source (Set.mem_univ _)
  rw [← sectionalCurvature_pullback (isMetricOn_chartMetric g he) isMetricOn_model hy hy'
    (hτ.of_le (WithTop.coe_le_coe.2 le_top)) hp u v]
  refine SpaceForm.sectionalCurvature_hyperbolicMetric he' hy' ?_
  have hi := injective_fderiv_of_pullsBack (isMetricOn_chartMetric g he) hy hp
  have hc : ![fderiv ℝ (SpaceForm.centralChart n ∘ φ ∘ e.symm) y u,
      fderiv ℝ (SpaceForm.centralChart n ∘ φ ∘ e.symm) y v] =
      (fderiv ℝ (SpaceForm.centralChart n ∘ φ ∘ e.symm) y).toLinearMap ∘ ![u, v] := by
    funext i
    fin_cases i <;> rfl
  rw [hc]
  exact huv.map' _ (LinearMap.ker_eq_bot.2 hi)

/-- Property. A manifold that is covered by isometric charts has constant curvature `-1`. -/
theorem hasConstantCurvature (h : ∀ x : M, ∃ φ, x ∈ φ.source ∧ IsIsometricChart g φ) :
    HasConstantCurvature g (-1) := by
  intro e he y hy u v huv
  obtain ⟨φ, hx, hφ⟩ := h (e.symm y)
  exact sectionalCurvature_eq hφ he hy hx huv

/-- Property. Two isometric charts `φ` and `ψ` differ by `ψ ∘ φ⁻¹`, an isometry between open subsets
of hyperbolic space. -/
theorem isIsometricChart_symm_trans (hφ : IsIsometricChart g φ) (hψ : IsIsometricChart g ψ) :
    IsIsometricChart (modelMetric n) (φ.symm.trans ψ) where
  contMDiffOn := hψ.contMDiffOn.comp (hφ.contMDiffOn_symm.mono Set.inter_subset_left)
    fun _ hp => hp.2
  contMDiffOn_symm := hφ.contMDiffOn.comp (hψ.contMDiffOn_symm.mono Set.inter_subset_left)
    fun _ hp => hp.2
  metric_mfderiv p hp v w := by
    have hp1 : p ∈ φ.target := hp.1
    have hp2 : φ.symm p ∈ ψ.source := hp.2
    have d1 : MDifferentiableAt (𝓡 n) (𝓡 n) φ.symm p :=
      (hφ.contMDiffOn_symm.contMDiffAt (φ.open_target.mem_nhds hp1)).mdifferentiableAt (by simp)
    have d2 : MDifferentiableAt (𝓡 n) (𝓡 n) ψ (φ.symm p) :=
      (hψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds hp2)).mdifferentiableAt (by simp)
    have d3 : MDifferentiableAt (𝓡 n) (𝓡 n) φ (φ.symm p) :=
      (hφ.contMDiffOn.contMDiffAt (φ.open_source.mem_nhds (φ.map_target hp1))).mdifferentiableAt
        (by simp)
    have h1 : mfderiv (𝓡 n) (𝓡 n) (φ.symm.trans ψ) p =
        (mfderiv (𝓡 n) (𝓡 n) ψ (φ.symm p)).comp (mfderiv (𝓡 n) (𝓡 n) φ.symm p) :=
      mfderiv_comp p d2 d1
    have h2 : (mfderiv (𝓡 n) (𝓡 n) φ (φ.symm p)).comp (mfderiv (𝓡 n) (𝓡 n) φ.symm p) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      have he : φ ∘ φ.symm =ᶠ[𝓝 p] id :=
        Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds hp1) fun q hq => φ.right_inv hq
      exact ((mfderiv_comp p d3 d1).symm.trans he.mfderiv_eq).trans mfderiv_id
    have h3 (a : EuclideanSpace ℝ (Fin n)) :
        mfderiv (𝓡 n) (𝓡 n) φ (φ.symm p) (mfderiv (𝓡 n) (𝓡 n) φ.symm p a) = a :=
      congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => L a) h2
    rw [h1, modelMetric_inner]
    refine (hψ.metric_mfderiv _ hp2 _ _).trans ?_
    refine (hφ.metric_mfderiv _ (φ.map_target hp1) _ _).symm.trans ?_
    refine (congrArg₂ (fun a b : EuclideanSpace ℝ (Fin n) =>
      (SpaceForm.model .neg n).metric (φ (φ.symm p)) a b) (h3 v) (h3 w)).trans ?_
    exact form_congr (SpaceForm.model .neg n).metric (φ.right_inv hp1) v w

/-- The Euclidean metric of `ℝⁿ` as a smooth metric on its tangent bundle. -/
def euclideanMetric (n : ℕ) : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x) :=
  LocalModels.metric (SpaceForm.isLocalMetric_euclidean (n := n))

/-- The inner products of `euclideanMetric` are the inner product of `ℝⁿ`. -/
theorem euclideanMetric_inner (x : EuclideanSpace ℝ (Fin n)) :
    (euclideanMetric n).inner x = (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _) :=
  SpaceForm.centralMetric_zero _

/-- Non-example. In dimension at least two no open subset of Euclidean space with a point is the
domain of an isometric chart in hyperbolic space. -/
theorem source_eq_empty_of_euclidean (hn : 2 ≤ n)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (SpaceForm.model .neg n).carrier}
    (h : IsIsometricChart (euclideanMetric n) φ) : φ.source = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have he : OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin n)) ∈
      atlas (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) := chartedSpaceSelf_atlas.2 rfl
  have huv : LinearIndependent ℝ ![EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℝ),
      EuclideanSpace.single (⟨1, by omega⟩ : Fin n) (1 : ℝ)] := by
    refine LinearIndependent.pair_iff.2 fun s t hst => ⟨?_, ?_⟩
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨0, by omega⟩) hst
    · simpa using congrArg (fun z : EuclideanSpace ℝ (Fin n) => z ⟨1, by omega⟩) hst
  have h1 := sectionalCurvature_eq h he (Set.mem_univ x) hx huv
  have h2 : (euclideanMetric n).inner = fun _ : EuclideanSpace ℝ (Fin n) =>
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    funext euclideanMetric_inner
  rw [h2, SpaceForm.sectionalCurvature_innerSL he (Set.mem_univ x) huv] at h1
  norm_num at h1

/-- The branch `t ↦ (sinh t, cosh t)` of the hyperbola `x² - y² = -1`, a homeomorphism from the line
onto hyperbolic space of dimension one. -/
def hyperbola : EuclideanSpace ℝ (Fin 1) ≃ₜ (SpaceForm.model .neg 1).carrier where
  toFun t := ⟨!₂[Real.sinh (t 0), Real.cosh (t 0)], by
    refine ⟨?_, Real.cosh_pos _⟩
    rw [SpaceForm.lorentzForm_apply]
    have := Real.cosh_sq (t 0)
    simp
    nlinarith⟩
  invFun x := !₂[Real.arsinh (x.1 0)]
  left_inv t := by
    ext i
    fin_cases i
    simp
  right_inv x := by
    obtain ⟨x, hx, hx'⟩ := x
    refine Subtype.ext ?_
    rw [SpaceForm.lorentzForm_apply] at hx
    ext i
    fin_cases i
    · simp
    · have h1 : x 0 ^ 2 + 1 = x 1 ^ 2 := by
        simp at hx
        nlinarith
      have h2 : √(1 + x 0 ^ 2) = x 1 := by
        rw [add_comm, h1, Real.sqrt_sq]
        exact hx'.le
      simpa [Real.cosh_arsinh] using h2
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact Real.continuous_sinh.comp (PiLp.continuous_apply 2 _ 0)
    · exact Real.continuous_cosh.comp (PiLp.continuous_apply 2 _ 0)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    exact Real.continuous_arsinh.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- The inclusion of hyperbolic space in `ℝⁿ⁺¹` is smooth. -/
theorem contMDiff_val : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
    (Subtype.val : SpaceForm.upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) := by
  intro p
  have h1 : (Subtype.val : SpaceForm.upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) =
      SpaceForm.sheetParam ∘ SpaceForm.centralChart n :=
    funext fun q => (SpaceForm.sheetParam_centralProj q.2).symm
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (SpaceForm.centralChart n) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
  have h3 : 0 < 1 - ‖SpaceForm.centralChart n p‖ ^ 2 := by
    have : ‖SpaceForm.centralChart n p‖ < 1 := SpaceForm.norm_centralProj_lt p.2
    nlinarith [norm_nonneg (SpaceForm.centralChart n p)]
  have h4 : ContDiffAt ℝ ∞ SpaceForm.sheetParam (SpaceForm.centralChart n p) :=
    (((contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt h3.ne').inv
      (Real.sqrt_pos.2 h3).ne').smul (FinRealProjectiveSpace.contDiff_affineLift _).contDiffAt
  rw [h1]
  exact h4.contMDiffAt.comp p h2

/-- A map to hyperbolic space is smooth if its coordinates in `ℝⁿ⁺¹` are smooth. -/
theorem contMDiff_of_val {f : EuclideanSpace ℝ (Fin n) → SpaceForm.upperSheet n}
    (hf : ContDiff ℝ ∞ fun x => (f x).1) : ContMDiff (𝓡 n) (𝓡 n) ∞ f := by
  have h1 : f = (SpaceForm.centralChart n).symm ∘ fun x => SpaceForm.centralProj (f x).1 :=
    funext fun x => ((SpaceForm.centralChart n).left_inv (Set.mem_univ (f x))).symm
  have h2 : ContDiff ℝ ∞ fun x => SpaceForm.centralProj (f x).1 :=
    contDiff_euclidean.2 fun i => (contDiff_euclidean.1 hf i.castSucc).div
      (contDiff_euclidean.1 hf (Fin.last n)) fun x => (f x).2.2.ne'
  rw [h1]
  refine ContMDiffOn.comp_contMDiff (t := (SpaceForm.centralChart n).target)
    (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas
      (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (f 0)))) h2.contMDiff fun x => ?_
  exact (SpaceForm.centralChart n).map_source (Set.mem_univ (f x))

/-- The coordinates of the hyperbola are smooth. -/
theorem contDiff_hyperbola : ContDiff ℝ ∞ fun t => (hyperbola t).1 := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact Real.contDiff_sinh.comp (contDiff_piLp_apply 2)
  · exact Real.contDiff_cosh.comp (contDiff_piLp_apply 2)

/-- The derivative of the hyperbola is `v ↦ (v cosh t, v sinh t)`. -/
theorem fderiv_hyperbola (t v : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (fun t => (hyperbola t).1) t v =
      !₂[Real.cosh (t 0) * v 0, Real.sinh (t 0) * v 0] := by
  have h := (contDiff_hyperbola.differentiable (by simp) t).hasFDerivAt
  have hp : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 1) => t 0)
      (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) t :=
    (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt
  ext i
  have hi := (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp t h
  fin_cases i
  · exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L v)
      (hi.unique ((Real.hasDerivAt_sinh (t 0)).comp_hasFDerivAt t hp))
  · exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L v)
      (hi.unique ((Real.hasDerivAt_cosh (t 0)).comp_hasFDerivAt t hp))

/-- Example. The hyperbola `t ↦ (sinh t, cosh t)` is an isometric chart of the whole line. -/
theorem isIsometricChart_hyperbola :
    IsIsometricChart (euclideanMetric 1) hyperbola.toOpenPartialHomeomorph where
  contMDiffOn := (contMDiff_of_val contDiff_hyperbola).contMDiffOn
  contMDiffOn_symm := by
    have h : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => (!₂[Real.arsinh (x 0)] :
        EuclideanSpace ℝ (Fin 1)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      exact Real.contDiff_arsinh.comp (contDiff_piLp_apply 2)
    exact (h.contMDiff.comp contMDiff_val).contMDiffOn
  metric_mfderiv t _ v w := by
    let f : EuclideanSpace ℝ (Fin 1) → SpaceForm.upperSheet 1 := hyperbola
    let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Subtype.val (f t)
    let B : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) := mfderiv (𝓡 1) (𝓡 1) f t
    have hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f := contMDiff_of_val contDiff_hyperbola
    have h : fderiv ℝ (Subtype.val ∘ f) t = A.comp B :=
      mfderiv_eq_fderiv.symm.trans (mfderiv_comp t (contMDiff_val.mdifferentiable (by simp) (f t))
        (hf.mdifferentiable (by simp) t))
    have h1 (a : EuclideanSpace ℝ (Fin 1)) :
        A (B a) = !₂[Real.cosh (t 0) * a 0, Real.sinh (t 0) * a 0] := by
      rw [← fderiv_hyperbola]
      exact congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L a) h.symm
    have h2 (a b : EuclideanSpace ℝ (Fin 1)) :
        SpaceForm.lorentzForm 1 (A (B a)) (A (B b)) = inner ℝ a b := by
      have h3 := Real.cosh_sq (t 0)
      rw [h1, h1, SpaceForm.lorentzForm_apply, PiLp.inner_apply]
      simp
      linear_combination a 0 * b 0 * h3
    rw [euclideanMetric_inner]
    exact h2 v w

end IsometricChartSanity

end Published.Hyperbolic

end
