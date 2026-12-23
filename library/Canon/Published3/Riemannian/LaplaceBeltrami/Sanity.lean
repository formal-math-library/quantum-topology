/-
Tests for the Laplace–Beltrami operator and the norm of the gradient on a Riemannian manifold.
-/
import Canon.Lemmas.Links3.Riemannian.IdentityChart
import Canon.Published3.Riemannian.LaplaceBeltrami
import Canon.Published3.Riemannian.Laplacian.Sanity
import Canon.Published3.Riemannian.ScalarCurvature.Sanity

/-!
# Tests for the Laplace–Beltrami operator

* Every chart of the atlas gives the same values, and `|∇f|² = g(∇f, ∇f)`.
* On Euclidean space it is the Laplacian of Mathlib, and `|∇f|²` is the square of the norm of the
  gradient of Mathlib.
* `Δ(f²) = 2 f Δf + 2 |∇f|²`, and `Δ` and `|∇f|²` are divided by `c` when the metric is multiplied
  by `c`.
* In hyperbolic space the function `eʳ` has `Δeʳ = 3 eʳ` and `|∇eʳ|² = e^{2r}`.
-/

namespace Published3.Riemannian.LaplaceBeltramiSanity

open Bundle
open scoped Manifold ContDiff Topology
open _root_.Riemannian (flatMetric hyperbolicMetric warpedMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {f : M → ℝ} {x : M}

/-- A function of class `C^k` at a point of the manifold is one in the preferred chart there. -/
theorem contDiffAt_chart {k : ℕ∞} (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) k f x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    ContDiffAt ℝ k (f ∘ e.symm) (e x) := by
  refine contMDiffAt_iff_contDiffAt.1 (ContMDiffAt.comp (e x) (by rwa [e.left_inv hx]) ?_)
  exact ((contMDiffOn_symm_of_mem_maximalAtlas (n := ∞)
    (IsManifold.subset_maximalAtlas he)).contMDiffAt
      (e.open_target.mem_nhds (e.map_source hx))).of_le (by exact_mod_cast le_top)

/-- The Laplacian depends only on the function near the point. -/
theorem laplacian_congr {m : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {F G : EuclideanSpace ℝ (Fin n) → ℝ} {y : EuclideanSpace ℝ (Fin n)} (h : F =ᶠ[𝓝 y] G) :
    laplacian m F y = laplacian m G y := by
  simp only [laplacian, hessian, h.fderiv_eq, h.fderiv.fderiv_eq]

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- The coordinate expressions of a function in two charts differ by the transition map. -/
theorem comp_symm_eventuallyEq {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    f ∘ e.symm =ᶠ[𝓝 (e x)] fun z => (f ∘ e'.symm) ((e' ∘ e.symm) z) := by
  have h1 : e.symm ⁻¹' e'.source ∈ 𝓝 (e x) :=
    (e.continuousAt_symm (e.map_source hx)).preimage_mem_nhds
      (by rw [e.left_inv hx]; exact e'.open_source.mem_nhds hx')
  filter_upwards [h1] with z hz
  exact congrArg f (e'.left_inv hz).symm

/-- Every chart of the atlas gives the same Laplacian of a function of class `C²` at a point. -/
theorem laplaceBeltrami_chart_independent (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    laplaceBeltrami g f x = laplacian (chartMetric g.inner e) (f ∘ e.symm) (e x) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hs
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hs
  obtain ⟨h0, -⟩ := _root_.Riemannian.transition_chartAt he hx
  have h1 := contDiffAt_chart (k := 2) hf he hx
  rw [laplaceBeltrami, laplacian_congr (comp_symm_eventuallyEq hs hx),
    LaplacianSanity.laplacian_comp (_root_.Riemannian.isMetricOn_chartMetric g hc)
      (_root_.Riemannian.isMetricOn_chartMetric g he) hy (by rw [h0]; exact e.map_source hx)
      ((_root_.Riemannian.contDiffAt_transition hc he hy (by rw [hl]; exact hx)).of_le
        (WithTop.coe_le_coe.2 le_top))
      (_root_.Riemannian.pullsBackNear_chartMetric g hc he hy (by rw [hl]; exact hx))
      (by rw [h0]; exact h1), h0]

/-- Every chart of the atlas gives the same norm of the gradient of a function of class `C¹` at a
point. -/
theorem gradientNormSqAt_chart_independent (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 f x)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) (hx : x ∈ e.source) :
    gradientNormSqAt g f x =
      fderiv ℝ (f ∘ e.symm) (e x) (gradient (chartMetric g.inner e) (f ∘ e.symm) (e x)) := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hs
  have hl := (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hs
  obtain ⟨h0, -⟩ := _root_.Riemannian.transition_chartAt he hx
  have h1 : DifferentiableAt ℝ (f ∘ e.symm)
      ((e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x)) := by
    rw [h0]
    exact (contDiffAt_chart (k := 1) hf he hx).differentiableAt (by simp)
  have hτ := (_root_.Riemannian.contDiffAt_transition hc he hy
    (by rw [hl]; exact hx)).differentiableAt (n := ∞) (by simp)
  have h2 := (comp_symm_eventuallyEq (f := f) hs hx).fderiv_eq (𝕜 := ℝ)
  have h3 := ScalarCurvatureSanity.gradient_pullback (_root_.Riemannian.isMetricOn_chartMetric g hc)
    (_root_.Riemannian.isMetricOn_chartMetric g he) hy (by rw [h0]; exact e.map_source hx) hτ
    (_root_.Riemannian.pullsBackNear_chartMetric g hc he hy (by rw [hl]; exact hx)) h1
  have h4 : gradient (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartAt (EuclideanSpace ℝ (Fin n)) x x) =
      gradient (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
        ((f ∘ e.symm) ∘ (e ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm))
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) := by
    rw [gradient_eq_inverse, gradient_eq_inverse, h2]
    rfl
  rw [gradientNormSqAt, h4, h2, ← h0, ← h3]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ => L (gradient _ _ _))
    (fderiv_comp _ h1 hτ)

/-- The squared norm of the gradient is `g(∇f, ∇f)`. -/
theorem gradientNormSqAt_eq_inner (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x) :
    gradientNormSqAt g f x =
      g.inner x (gradient (E := EuclideanSpace ℝ (Fin n)) g.inner f x)
        (gradient (E := EuclideanSpace ℝ (Fin n)) g.inner f x) := by
  refine Eq.trans ?_ (ScalarCurvatureSanity.inner_gradient f x _).symm
  rw [gradientNormSqAt, gradient_eq_inverse, _root_.Riemannian.LocalModels.chartMetric_chartAt,
    ← _root_.Riemannian.LocalModels.mfderiv_eq_fderiv_comp_symm hf]
  rfl

/-- The squared norm of the gradient is not negative, and it vanishes exactly at the critical
points. -/
theorem gradientNormSqAt_nonneg : 0 ≤ gradientNormSqAt g f x ∧ (gradientNormSqAt g f x = 0 ↔
    fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) = 0) := by
  have hm := _root_.Riemannian.isMetricOn_chartMetric g
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x)
  have hy := (chartAt (EuclideanSpace ℝ (Fin n)) x).map_source
    (mem_chart_source (EuclideanSpace ℝ (Fin n)) x)
  have h := ScalarCurvatureSanity.metric_gradient
    (f := f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) hm hy
  rw [gradientNormSqAt, ← h]
  set v := gradient (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) (chartAt (EuclideanSpace ℝ (Fin n)) x x)
  by_cases hv : v = 0
  · simp only [hv, map_zero, le_refl, true_iff, true_and]
    ext w
    rw [← h, hv, map_zero]
  · refine ⟨(hm.pos _ hy v hv).le, fun h0 => absurd h0 (hm.pos _ hy v hv).ne', fun h0 => ?_⟩
    rw [h, h0, zero_apply]

/-- The product rule `Δ(f²) = 2 f Δf + 2 |∇f|²`. -/
theorem laplaceBeltrami_sq (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 f x) :
    laplaceBeltrami g (fun z => f z * f z) x =
      2 * f x * laplaceBeltrami g f x + 2 * gradientNormSqAt g f x := by
  have hc := chart_mem_atlas (EuclideanSpace ℝ (Fin n)) x
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have hm := _root_.Riemannian.isMetricOn_chartMetric g hc
  have h1 := contDiffAt_chart (k := 2) hf hc hs
  have h2 := LaplacianSanity.laplacian_mul hm.symm h1 h1
  have h3 := ScalarCurvatureSanity.gradient_apply hm
    ((chartAt (EuclideanSpace ℝ (Fin n)) x).map_source hs)
    (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
  refine h2.trans (congrArg₂ _ ?_ (congrArg _ ?_))
  · rw [Function.comp_apply, (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hs, laplaceBeltrami]
    ring
  · rw [gradientNormSqAt]
    conv_rhs => rw [← _root_.Riemannian.LeviCivita.sum_smul_single (gradient _ _ _)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, h3, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring

end Manifold

section Coordinates

variable {n : ℕ}
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : EuclideanSpace ℝ (Fin n) => TangentSpace (𝓡 n) x))
  (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n))

/-- On `ℝⁿ` with any metric the operator is the Laplacian in the coordinates of `ℝⁿ`. -/
theorem laplaceBeltrami_coordinates :
    laplaceBeltrami g f x = laplacian (n := n) g.inner f x := by
  have h : chartMetric (M := EuclideanSpace ℝ (Fin n)) g.inner
      (OpenPartialHomeomorph.refl _) = g.inner :=
    funext fun z => _root_.Riemannian.Pinched.chartMetric_refl (E := EuclideanSpace ℝ (Fin n))
      g.inner z
  rw [laplaceBeltrami, chartAt_self_eq, h]
  rfl

/-- On `ℝⁿ` with any metric the norm of the gradient may be computed in the coordinates of `ℝⁿ`. -/
theorem gradientNormSqAt_coordinates :
    gradientNormSqAt g f x =
      fderiv ℝ f x (gradient (E := EuclideanSpace ℝ (Fin n)) g.inner f x) := by
  have h : chartMetric (M := EuclideanSpace ℝ (Fin n)) g.inner
      (OpenPartialHomeomorph.refl _) = g.inner :=
    funext fun z => _root_.Riemannian.Pinched.chartMetric_refl (E := EuclideanSpace ℝ (Fin n))
      g.inner z
  rw [gradientNormSqAt, chartAt_self_eq, h]
  rfl

/-- On Euclidean space the operator is the Laplacian of Mathlib. -/
theorem laplaceBeltrami_euclidean :
    laplaceBeltrami (flatMetric (EuclideanSpace ℝ (Fin n))) f x = Laplacian.laplacian f x := by
  rw [laplaceBeltrami_coordinates]
  exact LaplacianSanity.laplacian_euclidean f x

/-- On Euclidean space `|∇f|²` is the square of the norm of the gradient of Mathlib. -/
theorem gradientNormSqAt_euclidean :
    gradientNormSqAt (flatMetric (EuclideanSpace ℝ (Fin n))) f x = ‖_root_.gradient f x‖ ^ 2 := by
  rw [gradientNormSqAt_coordinates]
  refine (congrArg _ (ScalarCurvatureSanity.gradient_euclidean f x)).trans ?_
  rw [← real_inner_self_eq_norm_sq, ← inner_gradient_left]

/-- On the Euclidean line the function `x²` has the Laplacian `2`. -/
theorem laplaceBeltrami_line (x : EuclideanSpace ℝ (Fin 1)) :
    laplaceBeltrami (flatMetric (EuclideanSpace ℝ (Fin 1))) (fun z => z 0 ^ 2) x = 2 := by
  rw [laplaceBeltrami_coordinates]
  exact IdentityChart.laplacian_sq x

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the coordinate `μ` has `|∇μ|² = e^{-2r}`. -/
theorem gradientNormSqAt_hyperbolic (x : EuclideanSpace ℝ (Fin 3)) :
    gradientNormSqAt hyperbolicMetric (fun z => z 1) x = (Real.exp (x 0) ^ 2)⁻¹ := by
  have hd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => z 1) x = _root_.Riemannian.coord 1 :=
    (_root_.Riemannian.coord 1).fderiv
  rw [gradientNormSqAt_coordinates, hd]
  refine (congrArg _ (IdentityChart.gradient_hyperbolic x)).trans ?_
  simp

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the function `eʳ` has `Δeʳ = 3 eʳ` and
`|∇eʳ|² = e^{2r}`. -/
theorem laplaceBeltrami_hyperbolic (x : EuclideanSpace ℝ (Fin 3)) :
    laplaceBeltrami hyperbolicMetric (fun z => Real.exp (z 0)) x = 3 * Real.exp (x 0) ∧
      gradientNormSqAt hyperbolicMetric (fun z => Real.exp (z 0)) x = Real.exp (x 0) ^ 2 := by
  constructor
  · rw [laplaceBeltrami_coordinates]
    exact LaplacianSanity.laplacian_hyperbolic x
  · rw [gradientNormSqAt_coordinates]
    have hd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0)) x =
        Real.exp (x 0) • _root_.Riemannian.coord 0 :=
      HasFDerivAt.fderiv (f := fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0))
        (HasDerivAt.comp_hasFDerivAt (h₂ := Real.exp)
          (f := fun z : EuclideanSpace ℝ (Fin 3) => z 0) x
          (Real.hasDerivAt_exp (x 0)) (_root_.Riemannian.coord 0).hasFDerivAt)
    have hm : _root_.Riemannian.IsMetricOn (warpedMetric Real.exp Real.exp) Set.univ :=
      ⟨isOpen_univ, _root_.Riemannian.contDiff_warpedMetric_exp.contDiffOn,
        fun z => hyperbolicMetric.symm z, fun z _ => _root_.Riemannian.warpedMetric_exp_pos z⟩
    have hv : Real.exp (x 0) • EuclideanSpace.single 0 1 = gradient (warpedMetric Real.exp Real.exp)
        (fun z : EuclideanSpace ℝ (Fin 3) => Real.exp (z 0)) x :=
      ScalarCurvatureSanity.gradient_unique hm (Set.mem_univ x) fun w => by
        simp [hd, _root_.Riemannian.warpedMetric_apply]
    refine (congrArg _ hv.symm).trans ?_
    simp [hd, sq]

end Coordinates

end Published3.Riemannian.LaplaceBeltramiSanity
