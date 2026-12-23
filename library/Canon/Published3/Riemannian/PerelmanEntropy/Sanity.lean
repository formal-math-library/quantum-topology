/-
Tests for Perelman's entropy.
-/
import Canon.Lemmas.Links3.Riemannian.EuclideanOperators
import Canon.Lemmas.Links3.Riemannian.FlatTorusCurvature
import Canon.Lemmas.Manifold.FlatTorusVolumeMeasure
import Canon.Lemmas.Riemannian.ScaleMetric
import Canon.Published3.Riemannian.LaplaceBeltrami.Sanity
import Canon.Published3.Riemannian.PerelmanEntropy
import Canon.Riemannian.VolumeMeasure.Sanity
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# Tests for Perelman's entropy

The potential and the density determine each other, and in the potential the integrand is Perelman's
`(τ (|∇f|² + R) + f - n) (4πτ)^(-n/2) e^(-f)`. The entropy does not change when the metric and the
scale are multiplied by the same number. It is computed for constant densities on manifolds of
constant scalar curvature, with the flat torus and hyperbolic space as examples, and for the
Gaussian density on Euclidean space, where it is zero.
-/

namespace Published3.Riemannian.PerelmanEntropySanity

open Bundle MeasureTheory
open scoped Manifold ContDiff Topology
open _root_.Riemannian (flatMetric)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)} {u f : M → ℝ} {τ : ℝ} {x : M}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- The potential determines the density: `u = (4πτ)^(-n/2) e^(-f)`. -/
theorem density_eq (hτ : 0 < τ) (hu : 0 < u x) :
    u x = (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-densityPotential n u τ x) := by
  have h : 0 < 4 * Real.pi * τ := by positivity
  rw [densityPotential, neg_neg, Real.exp_log (by positivity), ← mul_assoc, ← Real.rpow_add h,
    neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- The density `(4πτ)^(-n/2) e^(-f)` has the potential `f`. -/
theorem densityPotential_eq (hτ : 0 < τ) (f : M → ℝ) :
    densityPotential n (fun z => (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f z)) τ = f := by
  have h : 0 < 4 * Real.pi * τ := by positivity
  funext z
  rw [densityPotential, ← mul_assoc, ← Real.rpow_add h, neg_div, add_neg_cancel, Real.rpow_zero,
    one_mul, Real.log_exp, neg_neg]

/-- Perelman's formula: for the density `(4πτ)^(-n/2) e^(-f)` the integrand is
`(τ (|∇f|² + R) + f - n) (4πτ)^(-n/2) e^(-f)`. -/
theorem entropyDensity_potential (hτ : 0 < τ) (f : M → ℝ) (x : M) :
    entropyDensity g (fun z => (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f z)) τ x =
      (τ * (gradientNormSqAt g f x + scalarCurvatureAt g x) + f x - n) *
        ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-f x)) := by
  rw [entropyDensity, densityPotential_eq hτ]

/-- The chain rule `|∇φ(u)|² = φ'(u)² |∇u|²`. -/
theorem gradientNormSqAt_comp {φ : ℝ → ℝ} {φ' : ℝ} (hφ : HasDerivAt φ φ' (u x))
    (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 u x) :
    gradientNormSqAt g (fun z => φ (u z)) x = φ' ^ 2 * gradientNormSqAt g u x := by
  have hs := mem_chart_source (EuclideanSpace ℝ (Fin n)) x
  have h1 : DifferentiableAt ℝ (u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) :=
    (LaplaceBeltramiSanity.contDiffAt_chart (k := 1) hu (chart_mem_atlas _ x) hs).differentiableAt
      (by simp)
  have h2 : HasDerivAt φ φ' ((u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x)) := by
    rwa [Function.comp_apply, (chartAt (EuclideanSpace ℝ (Fin n)) x).left_inv hs]
  have h3 : fderiv ℝ ((fun z => φ (u z)) ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) =
      φ' • fderiv ℝ (u ∘ (chartAt (EuclideanSpace ℝ (Fin n)) x).symm)
        (chartAt (EuclideanSpace ℝ (Fin n)) x x) :=
    (h2.comp_hasFDerivAt _ h1.hasFDerivAt).fderiv
  simp only [gradientNormSqAt, gradient_eq_inverse, h3, map_smul, smul_apply, smul_eq_mul]
  ring

/-- The integrand in terms of the density:
`τ (|∇u|² / u + R u) - u log u - (n/2 log (4πτ) + n) u`. -/
theorem entropyDensity_eq (hτ : 0 < τ) (hu : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 1 u x) (h0 : 0 < u x) :
    entropyDensity g u τ x =
      τ * (gradientNormSqAt g u x / u x + scalarCurvatureAt g x * u x) - u x * Real.log (u x) -
        (n / 2 * Real.log (4 * Real.pi * τ) + n) * u x := by
  have hp : 0 < 4 * Real.pi * τ := by positivity
  have hc : 0 < (4 * Real.pi * τ) ^ ((n : ℝ) / 2) := by positivity
  have h1 : HasDerivAt (fun t : ℝ => -Real.log ((4 * Real.pi * τ) ^ ((n : ℝ) / 2) * t)) (-(u x)⁻¹)
      (u x) := by
    have h2 := (((hasDerivAt_id (u x)).const_mul ((4 * Real.pi * τ) ^ ((n : ℝ) / 2))).log
      (by simpa using ⟨hc.ne', h0.ne'⟩)).neg
    refine h2.congr_deriv ?_
    simp only [id_eq, mul_one]
    field_simp
  have h3 : gradientNormSqAt g (densityPotential n u τ) x =
      (-(u x)⁻¹) ^ 2 * gradientNormSqAt g u x := gradientNormSqAt_comp h1 hu
  rw [entropyDensity, h3, densityPotential, Real.log_mul hc.ne' h0.ne', Real.log_rpow hp]
  field_simp
  ring

/-- The potential of a constant density on a manifold of constant scalar curvature `R`: for the
density `1 / V` with `V` the volume, the entropy is `τ R + log V - n/2 log (4πτ) - n`. -/
theorem entropy_const [MeasurableSpace M] [BorelSpace M] {R V : ℝ} (hτ : 0 < τ)
    (hR : ∀ x, scalarCurvatureAt g x = R) (hV : 0 < V)
    (hvol : (_root_.Riemannian.volumeMeasure g).real Set.univ = V) :
    entropy g (fun _ => V⁻¹) τ = τ * R + Real.log V - n / 2 * Real.log (4 * Real.pi * τ) - n := by
  have h3 : ∀ x : M, entropyDensity g (fun _ => V⁻¹) τ x =
      (τ * R + Real.log V - n / 2 * Real.log (4 * Real.pi * τ) - n) * V⁻¹ := fun x => by
    rw [entropyDensity_eq hτ contMDiffAt_const (inv_pos.2 hV),
      EuclideanOperators.gradientNormSqAt_const, hR, Real.log_inv]
    ring
  rw [entropy, integral_congr_ae (Filter.Eventually.of_forall h3), integral_const, hvol,
    smul_eq_mul]
  field_simp

/-- In hyperbolic three-space the constant density `1` has the integrand
`-6τ - 3/2 log (4πτ) - 3`. -/
theorem entropyDensity_hyperbolic (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin 3)) :
    entropyDensity _root_.Riemannian.hyperbolicMetric (fun _ => 1) τ x =
      -(6 * τ) - 3 / 2 * Real.log (4 * Real.pi * τ) - 3 := by
  rw [entropyDensity_eq hτ contMDiffAt_const one_pos, EuclideanOperators.gradientNormSqAt_const,
    EuclideanOperators.scalarCurvatureAt_hyperbolic, Real.log_one]
  push_cast
  ring

/-- On the flat torus of volume one the constant density `c` has the entropy
`-(log c + d/2 log (4πτ) + d) c`. -/
theorem entropy_torus (d : ℕ) (hτ : 0 < τ) {c : ℝ} (hc : 0 < c) :
    entropy (Manifold.FlatTorus.metric d) (fun _ => c) τ =
      -(Real.log c + d / 2 * Real.log (4 * Real.pi * τ) + d) * c := by
  have h : ∀ q, entropyDensity (Manifold.FlatTorus.metric d) (fun _ => c) τ q =
      -(Real.log c + d / 2 * Real.log (4 * Real.pi * τ) + d) * c := fun q => by
    rw [entropyDensity_eq hτ contMDiffAt_const hc, EuclideanOperators.gradientNormSqAt_const,
      scalarCurvatureAt, Published3.FlatTorus.chartMetric_eq (chart_mem_atlas _ q),
      FlatMetric.scalarCurvature_eq_zero]
    ring
  rw [entropy, integral_congr_ae (Filter.Eventually.of_forall h), integral_const,
    Manifold.FlatTorus.volumeMeasure_metric]
  simp

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] in
/-- The potential is unchanged when the scale is multiplied by `c` and the density by `c^(-n/2)`. -/
theorem densityPotential_scale {c : ℝ} (hc : 0 < c) (hτ : 0 < τ) (u : M → ℝ) :
    densityPotential n (fun z => c ^ (-(n : ℝ) / 2) * u z) (c * τ) = densityPotential n u τ := by
  funext z
  have h : (4 * Real.pi * (c * τ)) ^ ((n : ℝ) / 2) * (c ^ (-(n : ℝ) / 2) * u z) =
      (4 * Real.pi * τ) ^ ((n : ℝ) / 2) * u z := by
    rw [show 4 * Real.pi * (c * τ) = c * (4 * Real.pi * τ) by ring,
      Real.mul_rpow hc.le (by positivity), neg_div, Real.rpow_neg hc.le]
    field_simp
  rw [densityPotential, densityPotential, h]

/-- The entropy does not change when the metric and the scale are multiplied by `c`: for the
integrand this is `(c g, c^(-n/2) u, c τ) ↦ c^(-n/2)` times its value at `(g, u, τ)`. -/
theorem entropyDensity_scale {c : ℝ} (hc : 0 < c) (hτ : 0 < τ) (u : M → ℝ) (x : M) :
    entropyDensity (_root_.Riemannian.scaleMetric g c) (fun z => c ^ (-(n : ℝ) / 2) * u z) (c * τ)
      x = c ^ (-(n : ℝ) / 2) * entropyDensity g u τ x := by
  have hm : chartMetric (_root_.Riemannian.scaleMetric g c).inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x) = fun z =>
        c • chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x) z :=
    funext fun y => _root_.Riemannian.chartMetric_scaleMetric hc _ y
  have h1 : ∀ f : M → ℝ, gradientNormSqAt (_root_.Riemannian.scaleMetric g c) f x =
      c⁻¹ * gradientNormSqAt g f x := fun f => by
    rw [gradientNormSqAt, hm, ScalarCurvatureSanity.gradient_const_smul hc.ne', map_smul,
      smul_eq_mul, gradientNormSqAt]
  have h2 : scalarCurvatureAt (_root_.Riemannian.scaleMetric g c) x =
      c⁻¹ * scalarCurvatureAt g x := by
    rw [scalarCurvatureAt, hm, ScalarCurvatureSanity.scalarCurvature_const_smul hc.ne',
      scalarCurvatureAt]
  rw [entropyDensity, densityPotential_scale hc hτ, h1, h2, entropyDensity]
  field_simp

/-- **Scaling invariance** `W(c g, c τ) = W(g, τ)` of the entropy, for densities of the same total
mass. -/
theorem entropy_scale [MeasurableSpace M] [BorelSpace M] {c : ℝ} (hc : 0 < c) (hτ : 0 < τ)
    (u : M → ℝ) :
    entropy (_root_.Riemannian.scaleMetric g c) (fun z => c ^ (-(n : ℝ) / 2) * u z) (c * τ) =
      entropy g u τ := by
  have h : (ENNReal.ofReal (√c ^ n)).toReal = c ^ ((n : ℝ) / 2) := by
    rw [ENNReal.toReal_ofReal (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_natCast,
      ← Real.rpow_mul hc.le]
    congr 1
    ring
  simp only [entropy, entropyDensity_scale hc hτ]
  rw [integral_const_mul, _root_.Riemannian.volumeMeasure_scaleMetric hc, integral_smul_measure, h,
    smul_eq_mul, ← mul_assoc, ← Real.rpow_add hc, neg_div, neg_add_cancel, Real.rpow_zero, one_mul]

/-- On Euclidean space the Gaussian density `(4πτ)^(-n/2) e^(-|x|²/(4τ))` has the integrand
`(|x|²/(2τ) - n) u`. -/
theorem entropyDensity_gaussian (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    entropyDensity (flatMetric (EuclideanSpace ℝ (Fin n)))
      (fun z => (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2 / (4 * τ)))) τ x =
      (‖x‖ ^ 2 / (2 * τ) - n) *
        ((4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / (4 * τ)))) := by
  rw [entropyDensity_potential hτ (fun z : EuclideanSpace ℝ (Fin n) => ‖z‖ ^ 2 / (4 * τ)) x,
    EuclideanOperators.gradientNormSqAt_gaussian, EuclideanOperators.scalarCurvatureAt_flat]
  congr 1
  field_simp
  ring

/-- On Euclidean space the Gaussian density has the entropy zero, the least value there. -/
theorem entropy_gaussian (n : ℕ) (hτ : 0 < τ) :
    entropy (flatMetric (EuclideanSpace ℝ (Fin n)))
      (fun z => (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) * Real.exp (-(‖z‖ ^ 2 / (4 * τ)))) τ = 0 := by
  simp only [entropy, entropyDensity_gaussian hτ, _root_.Riemannian.VolumeMeasureSanity.flat]
  rcases n.eq_zero_or_pos with rfl | hn
  · refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [Subsingleton.elim x 0]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set c := (4 * Real.pi * τ) ^ (-(n : ℝ) / 2)
  have hb : 0 < (4 * τ)⁻¹ := by positivity
  have hint : ∀ k : ℕ, IntegrableOn (fun r : ℝ => r ^ k * Real.exp (-(4 * τ)⁻¹ * r ^ 2))
      (Set.Ioi 0) := fun k => by
    simpa using integrableOn_rpow_mul_exp_neg_mul_sq hb (s := k)
      (by linarith [k.cast_nonneg (α := ℝ)])
  have he : ∀ r : ℝ, -(r ^ 2 / (4 * τ)) = -(4 * τ)⁻¹ * r ^ 2 := fun r => by ring
  have hf : ∀ r : ℝ, r ^ (n - 1) * ((r ^ 2 / (2 * τ) - n) * (c * Real.exp (-(r ^ 2 / (4 * τ))))) =
      c * ((2 * τ)⁻¹ * (r ^ (n + 1) * Real.exp (-(4 * τ)⁻¹ * r ^ 2)) -
        n * (r ^ (n - 1) * Real.exp (-(4 * τ)⁻¹ * r ^ 2))) := fun r => by
    rw [he, show n + 1 = n - 1 + 2 by lia, pow_add]
    ring
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (m := 0)
    (f := fun r => -(c * (r ^ n * Real.exp (-(4 * τ)⁻¹ * r ^ 2))))
    (f' := fun r => r ^ (n - 1) * ((r ^ 2 / (2 * τ) - n) * (c * Real.exp (-(r ^ 2 / (4 * τ))))))
    (fun r _ => by
      refine (((hasDerivAt_pow n r).mul
        (((hasDerivAt_pow 2 r).const_mul (-(4 * τ)⁻¹)).exp)).const_mul c).neg.congr_deriv ?_
      rw [hf, pow_succ, ← Nat.sub_add_cancel (show 1 ≤ n from hn)]
      simp only [Nat.add_sub_cancel, Nat.cast_ofNat, Nat.reduceSub, pow_succ]
      field_simp
      ring)
    (by
      simp only [hf]
      exact (((hint _).const_mul _).sub ((hint _).const_mul _)).const_mul c)
    (by
      have h1 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg hb n).trans_tendsto
        (Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (by norm_num)))
      simpa using (h1.const_mul c).neg)
  rw [integral_fun_norm_addHaar volume
    (fun r : ℝ => (r ^ 2 / (2 * τ) - n) * (c * Real.exp (-(r ^ 2 / (4 * τ))))),
    finrank_euclideanSpace_fin]
  simp only [smul_eq_mul]
  rw [h]
  simp [hn.ne']

end Published3.Riemannian.PerelmanEntropySanity
