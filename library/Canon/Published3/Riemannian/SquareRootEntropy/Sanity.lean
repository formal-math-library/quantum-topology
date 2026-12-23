/-
Tests for Perelman's entropy as a functional of the square root of the density.
-/
import Canon.Lemmas.Links3.Riemannian.EuclideanOperators
import Canon.Lemmas.Links3.Riemannian.FlatVolume
import Canon.Lemmas.Links3.Riemannian.HyperbolicSpace
import Canon.Published3.Riemannian.PerelmanEntropy.Sanity
import Canon.Published3.Riemannian.SquareRootEntropy
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Tests for Perelman's entropy in the square root of the density

* For a positive function `w` the entropy is Perelman's entropy of the density `w²`.
* The entropy does not change when the metric and `τ` are multiplied by the same number.
* On the flat line the Gaussian density of variance `2σ` has the entropy `(s - 1 - log s) / 2` for
  `s = τ / σ`, which is `0` for `σ = τ`.
* On hyperbolic space the function `eʳ` gives all terms of the integrand.
-/

namespace Published3.Riemannian.SquareRootEntropySanity

open Bundle MeasureTheory
open scoped Manifold ContDiff
open _root_.Riemannian (flatMetric hyperbolicMetric scaleMetric)
open PerelmanEntropySanity (gradientNormSqAt_comp)

set_option maxSynthPendingDepth 3

section Manifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {w : M → ℝ} {x : M}

/-- **Property of the source.** For a positive function `w` the integrand is that of Perelman's
entropy for the density `u = w²`, which is `(τ (|∇f|² + R) + f - n) u` for `u = (4πτ)^(-n/2)
e^(-f)`. -/
theorem density_eq {τ : ℝ} (hτ : 0 < τ) (hw : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 w x) (h0 : 0 < w x) :
    sqrtEntropyDensity g w τ x = entropyDensity g (fun z => w z ^ 2) τ x := by
  have h : HasDerivAt (fun t : ℝ => t ^ 2) (2 * w x) (w x) := by simpa using hasDerivAt_pow 2 (w x)
  have h2 : ContDiff ℝ 1 fun t : ℝ => t ^ 2 := contDiff_id.pow 2
  have h3 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 (fun z => w z ^ 2) x := h2.contMDiff.contMDiffAt.comp x hw
  rw [PerelmanEntropySanity.entropyDensity_eq hτ h3 (by positivity), sqrtEntropyDensity,
    gradientNormSqAt_comp h hw]
  field_simp
  ring

/-- **Property of the source.** For a positive function `w` of class `C¹` the entropy is Perelman's
entropy of the density `w²`. -/
theorem entropy_eq [MeasurableSpace M] [BorelSpace M] {τ : ℝ} (hτ : 0 < τ)
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) 1 w) (h0 : ∀ x, 0 < w x) :
    sqrtEntropy g w τ = entropy g (fun z => w z ^ 2) τ :=
  integral_congr_ae <| .of_forall fun x => density_eq hτ (hw x) (h0 x)

/-- **Property of the source.** The entropy does not change when the metric and `τ` are multiplied
by the same positive number `c`. The density `w²` is then divided by `c^(n/2)`. -/
theorem entropy_scale [MeasurableSpace M] [BorelSpace M] {c τ : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (w : M → ℝ) :
    sqrtEntropy (scaleMetric g c) (fun z => (√(√c ^ n))⁻¹ * w z) (c * τ) = sqrtEntropy g w τ := by
  set a := √c ^ n with ha
  have ha0 : 0 < a := by positivity
  have hcm : ∀ x, _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric
      (scaleMetric g c).inner (chartAt (EuclideanSpace ℝ (Fin n)) x) = fun y => c •
        _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
          (chartAt (EuclideanSpace ℝ (Fin n)) x) y := fun x =>
    funext (_root_.Riemannian.chartMetric_scaleMetric hc _)
  have hR : ∀ x, scalarCurvatureAt (scaleMetric g c) x = c⁻¹ * scalarCurvatureAt g x := fun x => by
    rw [scalarCurvatureAt, hcm, ScalarCurvatureSanity.scalarCurvature_const_smul hc.ne',
      scalarCurvatureAt]
  have hG : ∀ x, gradientNormSqAt (scaleMetric g c) (fun z => (√a)⁻¹ * w z) x =
      c⁻¹ * a⁻¹ * gradientNormSqAt g w x := fun x => by
    have h : (fun z => (√a)⁻¹ * w z) ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm =
        (√a)⁻¹ • (w ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm) := rfl
    rw [gradientNormSqAt, hcm, ScalarCurvatureSanity.gradient_const_smul hc.ne', h,
      gradient_eq_inverse, fderiv_const_smul_field, Pi.smul_apply]
    have := Real.sq_sqrt ha0.le
    simp only [map_smul, smul_apply, smul_eq_mul, gradientNormSqAt, gradient_eq_inverse]
    field_simp
    rw [this, mul_comm]
  have hl : Real.log a = n / 2 * Real.log c := by
    rw [ha, Real.log_pow, Real.log_sqrt hc.le]
    ring
  have hd : ∀ x, sqrtEntropyDensity (scaleMetric g c) (fun z => (√a)⁻¹ * w z) (c * τ) x =
      a⁻¹ * sqrtEntropyDensity g w τ x := fun x => by
    rw [sqrtEntropyDensity, hG, hR, mul_pow, inv_pow, Real.sq_sqrt ha0.le, sqrtEntropyDensity,
      show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
      Real.log_mul hc.ne' (by positivity)]
    rcases eq_or_ne (w x) 0 with h0 | h0
    · simp only [h0]
      field_simp
      ring
    · rw [Real.log_mul (inv_ne_zero ha0.ne') (pow_ne_zero 2 h0), Real.log_inv, hl]
      field_simp
      ring
  simp only [sqrtEntropy, hd]
  rw [_root_.Riemannian.volumeMeasure_scaleMetric hc, integral_smul_measure,
    ENNReal.toReal_ofReal ha0.le, integral_const_mul, smul_eq_mul, mul_inv_cancel_left₀ ha0.ne']

end Manifold

/-- **Value.** On a point the entropy of the function with the value `a` is `-a² log a²`. -/
theorem entropy_point (a τ : ℝ) :
    sqrtEntropy (flatMetric (EuclideanSpace ℝ (Fin 0))) (fun _ => a) τ =
      -(a ^ 2 * Real.log (a ^ 2)) := by
  have hG : gradientNormSqAt (flatMetric (EuclideanSpace ℝ (Fin 0))) (fun _ => a) 0 = 0 := by
    rw [gradientNormSqAt, Subsingleton.elim (gradient _ _ _) 0, map_zero]
  rw [sqrtEntropy, integral_point, sqrtEntropyDensity, hG]
  simp [scalarCurvatureAt, scalarCurvature]

/-- **Example.** Projective space of dimension `n` with the metric of the round sphere and the
volume `V` has the entropy `τ n (n - 1) + log V - n/2 log (4πτ) - n` at the constant function
`V^(-1/2)`. -/
theorem entropy_projective (n : ℕ) [MeasurableSpace (FinRealProjectiveSpace n)]
    [BorelSpace (FinRealProjectiveSpace n)] {τ V : ℝ} (hτ : 0 < τ)
    (hV : (_root_.Riemannian.volumeMeasure (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_elliptic (n := n)))).real Set.univ = V) :
    sqrtEntropy (_root_.Riemannian.LocalModels.metric
      (_root_.SpaceForm.isLocalMetric_elliptic (n := n))) (fun _ => √V⁻¹) τ =
      τ * (n * (n - 1)) + Real.log V - n / 2 * Real.log (4 * Real.pi * τ) - n := by
  have : Nonempty (FinRealProjectiveSpace n) := ⟨FinRealProjectiveSpace.affineInv 0 0⟩
  have hV0 : 0 < V := hV ▸ ENNReal.toReal_pos
    (_root_.Riemannian.volumeMeasure_pos_of_isOpen _ isOpen_univ Set.univ_nonempty).ne'
    (_root_.Riemannian.volumeMeasure_compact_lt_top _ isCompact_univ).ne
  rw [entropy_eq hτ contMDiff_const fun _ => by positivity, Real.sq_sqrt (by positivity),
    PerelmanEntropySanity.entropy_const hτ (ScalarCurvatureSanity.scalarCurvatureAt_projective n)
      hV0 hV]

/-- **Value.** On hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the function `w = eʳ` has `|∇w|² =
w²`, the scalar curvature is `-6`, and the integrand is `-(2τ + 2r + 3/2 log (4πτ) + 3) e^{2r}`. -/
theorem density_hyperbolic (τ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    sqrtEntropyDensity hyperbolicMetric (fun z => Real.exp (z 0)) τ x =
      -(2 * τ + 2 * x 0 + 3 / 2 * Real.log (4 * Real.pi * τ) + 3) * Real.exp (x 0) ^ 2 := by
  rw [sqrtEntropyDensity, HyperbolicSpace.gradientNormSqAt_exp,
    EuclideanOperators.scalarCurvatureAt_hyperbolic, Real.log_pow, Real.log_exp]
  push_cast
  ring

/-- **Example.** On the flat line let `w²` be the Gaussian density of variance `2σ`. The entropy is
`(s - 1 - log s) / 2` with `s = τ / σ`. It is `0` for `σ = τ` and positive otherwise. -/
theorem entropy_gaussian {σ τ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ) :
    sqrtEntropy (flatMetric (EuclideanSpace ℝ (Fin 1)))
        (fun x => √((√(4 * Real.pi * σ))⁻¹ * Real.exp (-x 0 ^ 2 / (4 * σ)))) τ =
      (τ / σ - 1 - Real.log (τ / σ)) / 2 := by
  set v : NNReal := ⟨2 * σ, by positivity⟩ with hv
  have hv0 : v ≠ 0 := fun h => (by positivity : 2 * σ ≠ 0) (congrArg NNReal.toReal h)
  have hG : ∀ x : EuclideanSpace ℝ (Fin 1), gradientNormSqAt (flatMetric _) (fun z => z 0) x = 1 :=
    fun x => by
      have h : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) => z 0) (EuclideanSpace.single 0 1)
          x := by
        refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt.congr_fderiv ?_
        ext w
        simp [EuclideanSpace.inner_single_left]
      rw [LaplaceBeltramiSanity.gradientNormSqAt_euclidean, h.gradient]
      simp
  have hd : ∀ x : EuclideanSpace ℝ (Fin 1), sqrtEntropyDensity (flatMetric _)
      (fun x => √((√(4 * Real.pi * σ))⁻¹ * Real.exp (-x 0 ^ 2 / (4 * σ)))) τ x =
      ProbabilityTheory.gaussianPDFReal 0 v (x 0) *
        ((τ / σ + 1) / (4 * σ) * x 0 ^ 2 - (1 + Real.log (τ / σ) / 2)) := fun x => by
    set k := (√(4 * Real.pi * σ))⁻¹ with hk
    have hk0 : 0 < k := by positivity
    have hu : 0 < k * Real.exp (-x 0 ^ 2 / (4 * σ)) := by positivity
    have hφ : HasDerivAt (fun t => √(k * Real.exp (-t ^ 2 / (4 * σ))))
        (-(x 0 / (4 * σ)) * √(k * Real.exp (-x 0 ^ 2 / (4 * σ)))) (x 0) := by
      convert ((((hasDerivAt_pow 2 (x 0)).fun_neg.div_const (4 * σ)).exp.const_mul k).sqrt
        hu.ne') using 1
      rw [eq_div_iff (by positivity)]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      linear_combination (-(x 0 / (2 * σ))) * Real.sq_sqrt hu.le
    have hp : ProbabilityTheory.gaussianPDFReal 0 v (x 0) = k * Real.exp (-x 0 ^ 2 / (4 * σ)) := by
      rw [ProbabilityTheory.gaussianPDFReal, sub_zero, hk, show (v : ℝ) = 2 * σ from rfl,
        show 2 * Real.pi * (2 * σ) = 4 * Real.pi * σ by ring, show 2 * (2 * σ) = 4 * σ by ring]
    have hl : Real.log k = -(Real.log (4 * Real.pi * σ) / 2) := by
      rw [hk, Real.log_inv, Real.log_sqrt (by positivity)]
    rw [sqrtEntropyDensity, gradientNormSqAt_comp (u := fun z : EuclideanSpace ℝ (Fin 1) => z 0) hφ
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.contMDiffAt, hG,
      EuclideanOperators.scalarCurvatureAt_flat, hp, mul_pow,
      Real.sq_sqrt hu.le, Real.log_mul hk0.ne' (Real.exp_ne_zero _), Real.log_exp, hl,
      Real.log_mul (by positivity) hσ.ne', Real.log_mul (by positivity) hτ.ne',
      Real.log_div hτ.ne' hσ.ne']
    push_cast
    field_simp
    ring
  have hI : ∫ t, ((τ / σ + 1) / (4 * σ) * t ^ 2 - (1 + Real.log (τ / σ) / 2))
      ∂ProbabilityTheory.gaussianReal 0 v = (τ / σ - 1 - Real.log (τ / σ)) / 2 := by
    have h2 : ∫ t, t ^ 2 ∂ProbabilityTheory.gaussianReal 0 v = 2 * σ :=
      (ProbabilityTheory.variance_of_integral_eq_zero aemeasurable_id
        ProbabilityTheory.integral_id_gaussianReal).symm.trans
        ProbabilityTheory.variance_id_gaussianReal
    have h3 : Integrable (fun t : ℝ => t ^ 2) (ProbabilityTheory.gaussianReal 0 v) :=
      (ProbabilityTheory.memLp_id_gaussianReal 2).integrable_sq
    rw [integral_sub (h3.const_mul _) (integrable_const _), integral_const_mul, h2]
    simp
    field_simp
    ring
  rw [sqrtEntropy, volumeMeasure_flatMetric]
  simp only [hd]
  rw [← hI, ProbabilityTheory.integral_gaussianReal_eq_integral_smul hv0,
    ← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).symm.integral_comp',
    ← (volume_preserving_funUnique (Fin 1) ℝ).integral_comp']
  rfl

end Published3.Riemannian.SquareRootEntropySanity
