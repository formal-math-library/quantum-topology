import Canon.Hyperbolic.Lobachevsky
import Canon.Lemmas.Links.SixJ.PhaseFunction
import Canon.Published.SixJ.MurakamiYano.Sanity
import Canon.Published.SixJ.PhaseFunction
import Canon.Published.SixJ.SaddlePoint
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.LogTrigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The phase function of a quantum `6j`-symbol: values and first properties

The logarithm of the sine is holomorphic on the complex plane without the real numbers `u ≤ 0` and
`u ≥ 1`, and the log-sine integral is its antiderivative that vanishes at `0`. For real arguments it
is a multiple of the Lobachevsky function. At a saddle point `w` of the phase function the number
`exp (-2 π i w)` is a root of the polynomial of Murakami and Yano, and there is at most one saddle
point. For the six labels `1 / 4`, the regular spherical tetrahedron with right angles, it is
`7 / 8 + i log 2 / (4 π)`.
-/

namespace Published.SixJ.PhaseFunctionSanity

open Set Complex ComplexConjugate Filter Topology

open scoped Real

section LogSine

/-- Property. The function is a logarithm of the sine. -/
theorem exp_logSine_of_im_ne_zero {u : ℂ} (hu : u.im ≠ 0) : exp (logSine u) = sin (π * u) :=
  exp_logSine (sin_pi_mul_ne_zero hu)

/-- Property. The logarithm of the sine is real between `0` and `1`. -/
theorem logSine_ofReal {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    logSine x = Real.log (Real.sin (π * x)) := by
  rw [logSine_eq_log_sin (by simpa) (by simpa), ofReal_log
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right Real.pi_pos h1)).le]
  push_cast
  rfl

/-- Value. At the integers, where the sine vanishes. -/
theorem logSine_intCast (n : ℤ) : logSine n = -(π * I * (n - 1 / 2)) - Real.log 2 := by
  have h : exp (2 * π * I * n) = 1 := exp_eq_one_iff.2 ⟨n, by ring⟩
  simp [logSine, h]

/-- Property. The logarithm of the sine is holomorphic on the complex plane without the real numbers
`u ≤ 0` and `u ≥ 1`. -/
theorem differentiableAt_logSine {u : ℂ} (hu : u.im ≠ 0 ∨ 0 < u.re ∧ u.re < 1) :
    DifferentiableAt ℂ logSine u := by
  rcases hu with hu | ⟨h0, h1⟩
  · exact (hasDerivAt_logSine hu).differentiableAt
  · exact (hasDerivAt_logSine_of_re h0 h1).differentiableAt

/-- Property. In the upper half plane the logarithm of the sine decreases by `π i` if `1` is added
to the argument. -/
theorem logSine_add_one {u : ℂ} (hu : 0 < u.im) : logSine (u + 1) = logSine u - π * I := by
  have h : exp (2 * π * I * (u + 1)) = exp (2 * π * I * u) := by
    rw [mul_add, mul_one, exp_add, exp_two_pi_mul_I, mul_one]
  have h' : 0 ≤ (u + 1).im := by simpa using hu.le
  simp only [logSine, if_pos h', if_pos hu.le, h]
  ring

/-- Property. The logarithm of the sine commutes with complex conjugation. -/
theorem logSine_conj {u : ℂ} (hu : u.im ≠ 0) : logSine (conj u) = conj (logSine u) := by
  have h (v : ℂ) (hv : 0 < v.im) : logSine (conj v) = conj (logSine v) := by
    have h₁ : 1 - exp (2 * π * I * v) ∈ slitPlane := by
      rw [sub_eq_add_neg]
      refine mem_slitPlane_of_norm_lt_one ?_
      have := norm_exp_two_pi_mul v
      rw [if_pos hv.le] at this
      rw [norm_neg, this, Real.exp_lt_one_iff, neg_lt_zero]
      positivity
    have h₂ : ¬ 0 ≤ (conj v).im := by simpa using hv
    simp only [logSine, if_pos hv.le, if_neg h₂, map_sub, map_mul, conj_ofReal, conj_I, map_one,
      map_div₀, map_ofNat]
    rw [← log_conj _ (slitPlane_arg_ne_pi h₁), map_sub, map_one, ← exp_conj]
    simp only [map_mul, conj_ofReal, conj_I, map_ofNat]
  rcases hu.lt_or_gt with hu | hu
  · rw [← conj_conj (logSine (conj u)), ← h (conj u) (by simpa), conj_conj]
  · exact h u hu

/-- Property. The logarithm of the sine is symmetric under the reflection at `1 / 2`. -/
theorem logSine_one_sub {u : ℂ} (hu : u.im ≠ 0) : logSine (1 - u) = logSine u := by
  have h (v : ℂ) (hv : 0 < v.im) : logSine (1 - v) = logSine v := by
    have h₁ : ¬ 0 ≤ (1 - v).im := by simpa using hv
    have h₂ : exp (2 * π * -I * (1 - v)) = exp (2 * π * I * v) := by
      rw [show 2 * π * -I * (1 - v) = 2 * π * I * v - 2 * π * I by ring, exp_sub, exp_two_pi_mul_I,
        div_one]
    simp only [logSine, if_pos hv.le, if_neg h₁, h₂]
    ring
  rcases hu.lt_or_gt with hu | hu
  · rw [← h (1 - u) (by simpa), sub_sub_cancel]
  · exact h u hu

end LogSine

section LogSineIntegral

/-- Property. For real numbers between `0` and `1` the log-sine integral is an integral of the real
function `log sin`. -/
theorem logSineIntegral_eq_integral {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logSineIntegral x = ((π⁻¹ * ∫ u in (0 : ℝ)..π * x, Real.log (Real.sin u) : ℝ) : ℂ) :=
  logSineIntegral_ofReal h0 h1

/-- Property. Outside the real line the log-sine integral is an antiderivative of the logarithm of
the sine. -/
theorem deriv_logSineIntegral {v : ℂ} (hv : v.im ≠ 0) : deriv logSineIntegral v = logSine v :=
  (hasDerivAt_logSineIntegral_of_im_ne_zero hv).deriv

/-- Value. `S(1) = -log 2`. -/
theorem logSineIntegral_one : logSineIntegral 1 = -Real.log 2 := by
  have h := logSineIntegral_ofReal zero_le_one le_rfl
  rw [mul_one, integral_log_sin_zero_pi] at h
  rw [← ofReal_one, h]
  push_cast
  field_simp

/-- Property. The log-sine integral of a real number in terms of the Lobachevsky function. -/
theorem logSineIntegral_eq_lobachevsky {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    logSineIntegral x = ((-Hyperbolic.lobachevsky (π * x) / π - x * Real.log 2 : ℝ) : ℂ) := by
  have h5 : ∫ u in (0 : ℝ)..π * x, Real.log |2 * Real.sin u| =
      ∫ u in (0 : ℝ)..π * x, (Real.log 2 + Real.log (Real.sin u)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(countable_singleton π).ae_notMem MeasureTheory.volume] with u hu hu'
    rw [uIoc_of_le (by positivity)] at hu'
    have hs : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu'.1
      (lt_of_le_of_ne (hu'.2.trans (mul_le_of_le_one_right Real.pi_nonneg h1)) hu)
    rw [abs_of_pos (by positivity), Real.log_mul two_ne_zero hs.ne']
  have h6 : IntervalIntegrable (fun u => Real.log (Real.sin u)) MeasureTheory.volume 0 (π * x) :=
    intervalIntegrable_log_sin
  rw [logSineIntegral_ofReal h0 h1, Hyperbolic.lobachevsky, h5,
    intervalIntegral.integral_add intervalIntegrable_const h6, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul]
  congr 1
  field_simp
  ring

/-- Property. The log-sine integral is the antiderivative of `log sin (π v)` on the strip that
vanishes at `0`. -/
theorem eq_logSineIntegral {F : ℂ → ℂ}
    (hF : ∀ v : ℂ, 0 < v.re → v.re < 1 → HasDerivAt F (log (sin (π * v))) v)
    (h0 : Tendsto (fun x : ℝ => F x) (𝓝[>] 0) (𝓝 0)) {v : ℂ} (hv : 0 < v.re) (hv' : v.re < 1) :
    F v = logSineIntegral v := by
  set s : Set ℂ := {v | 0 < v.re ∧ v.re < 1} with hs
  have hd (v : ℂ) (hv : v ∈ s) : HasDerivAt (F - logSineIntegral) 0 v :=
    ((hF v hv.1 hv.2).sub (hasDerivAt_logSineIntegral hv.1 hv.2)).congr_deriv (sub_self _)
  have hconv : Convex ℝ s :=
    (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  have hopen : IsOpen s :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  have hconst (x : ℝ) (hx : x ∈ Ioo 0 1) : F x - logSineIntegral x = F v - logSineIntegral v :=
    hopen.is_const_of_deriv_eq_zero hconv.isPreconnected
      (fun u hu => (hd u hu).differentiableAt.differentiableWithinAt) (fun u hu => (hd u hu).deriv)
      (by simpa [s] using hx) ⟨hv, hv'⟩
  have hS : Tendsto (fun x : ℝ => logSineIntegral x) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ =>
        ((π⁻¹ * ∫ u in (0 : ℝ)..π * x, Real.log (Real.sin u) : ℝ) : ℂ) :=
      continuous_ofReal.comp (continuous_const.mul ((intervalIntegral.continuous_primitive
        (fun a b => intervalIntegrable_log_sin) 0).comp (continuous_const.mul continuous_id)))
    have h := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [mul_zero, intervalIntegral.integral_same, ofReal_zero] at h
    refine h.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (logSineIntegral_ofReal hx.1.le hx.2.le).symm
  have hlim := h0.sub hS
  rw [sub_zero] at hlim
  have hlim' : Tendsto (fun x : ℝ => F x - logSineIntegral x) (𝓝[>] 0)
      (𝓝 (F v - logSineIntegral v)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    exact (hconst x hx).symm
  exact sub_eq_zero.1 (tendsto_nhds_unique hlim' hlim)

/-- Property. The log-sine integral commutes with complex conjugation. -/
theorem logSineIntegral_conj {v : ℂ} (hv : v.im ≠ 0) :
    logSineIntegral (conj v) = conj (logSineIntegral v) := by
  rw [logSineIntegral, logSineIntegral, map_mul, ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  rw [← logSine_conj (by simpa using ⟨ht.1.ne', hv⟩), map_mul, conj_ofReal]

end LogSineIntegral

section SaddlePoint

/-- Value. If all bounds agree with `x`, the phase function has the value `π i x` at `x`. -/
theorem phaseFunction_self (x : ℝ) : phaseFunction (fun _ => x) (fun _ => x) x = π * I * x := by
  simp [phaseFunction, logSineIntegral]

/-- Property. The exponential of the derivative of the phase function is the quotient of two
successive terms of Racah's sum, in the limit of large `r`. -/
theorem exp_deriv_phaseFunction {τ κ : Fin 4 → ℝ} {w : ℂ} (hw : w.im ≠ 0) :
    exp (deriv (phaseFunction τ κ) w) =
      -(∏ a, sin (π * (κ a - w))) / ∏ a, sin (π * (w - τ a)) := by
  rw [(hasDerivAt_phaseFunction hw).deriv, exp_add, exp_sub, exp_pi_mul_I, exp_sum, exp_sum,
    Finset.prod_congr rfl fun a _ => exp_logSine (sin_pi_mul_ne_zero (u := w - τ a) (by simpa)),
    Finset.prod_congr rfl fun a _ => exp_logSine (sin_pi_mul_ne_zero (u := κ a - w) (by simpa))]
  ring

/-- The sine of a difference in terms of exponentials. -/
theorem sin_pi_mul_sub (a b : ℂ) : sin (π * (a - b)) =
    exp (-(π * I * (a + b))) * (exp (2 * π * I * a) - exp (2 * π * I * b)) / (2 * I) := by
  have h₁ : exp (-(π * I * (a + b))) * exp (2 * π * I * a) = exp (π * (a - b) * I) := by
    rw [← exp_add]
    congr 1
    ring
  have h₂ : exp (-(π * I * (a + b))) * exp (2 * π * I * b) = exp (-(π * (a - b)) * I) := by
    rw [← exp_add]
    congr 1
    ring
  have h₃ : exp (-(π * I * (a + b))) * (exp (2 * π * I * a) - exp (2 * π * I * b)) =
      exp (π * (a - b) * I) - exp (-(π * (a - b)) * I) := by
    rw [mul_sub, h₁, h₂]
  rw [h₃, sin, eq_div_iff (by simp)]
  linear_combination (exp (-(π * (a - b)) * I) - exp (π * (a - b) * I)) * I_mul_I

/-- The equation of the critical points in terms of `exp (2 π i w)`. -/
theorem prod_sin_add_prod_sin {τ κ : Fin 4 → ℝ} (h : ∑ a, κ a = ∑ a, τ a + 1) (w : ℂ) :
    ∏ a, sin (π * (w - τ a)) + ∏ a, sin (π * (κ a - w)) =
      exp (-(π * I * (4 * w + ∑ a, (τ a : ℂ)))) / 16 *
        (∏ a, (exp (2 * π * I * w) - exp (2 * π * I * τ a)) -
          ∏ a, (exp (2 * π * I * w) - exp (2 * π * I * κ a))) := by
  have h' : ∑ a, (κ a : ℂ) = ∑ a, (τ a : ℂ) + 1 := by exact_mod_cast h
  have e₁ : ∏ a, exp (-(π * I * (w + τ a))) = exp (-(π * I * (4 * w + ∑ a, (τ a : ℂ)))) := by
    rw [← exp_sum]
    congr 1
    simp only [Fin.sum_univ_four]
    ring
  have e₂ : ∏ a, exp (-(π * I * (κ a + w))) = -exp (-(π * I * (4 * w + ∑ a, (τ a : ℂ)))) := by
    rw [← exp_sum, ← exp_sub_pi_mul_I]
    congr 1
    simp only [Fin.sum_univ_four] at h' ⊢
    linear_combination -(π * I) * h'
  have e₃ : ∏ a, (exp (2 * π * I * κ a) - exp (2 * π * I * w)) =
      ∏ a, (exp (2 * π * I * w) - exp (2 * π * I * κ a)) := by
    simp only [Fin.prod_univ_four]
    ring
  have e₄ : ∏ _a : Fin 4, (2 * I) = 16 := by
    simp only [Fin.prod_univ_four]
    linear_combination 16 * (I * I - 1) * I_mul_I
  simp_rw [sin_pi_mul_sub]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib, e₄, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib, e₁, e₂, e₃]
  ring

/-- Two products of four linear factors with roots on the unit circle and equal constant terms agree
if they agree at two points of the open unit disc other than `0`. -/
theorem prod_sub_eq_of_eq {p q : Fin 4 → ℂ} (hp : ∀ a, ‖p a‖ = 1) (hq : ∀ a, ‖q a‖ = 1)
    (h : ∏ a, p a = ∏ a, q a) {z₁ z₂ : ℂ} (hz : z₁ ≠ z₂) (h₁ : ‖z₁‖ < 1) (h₂ : ‖z₂‖ < 1)
    (h₁' : z₁ ≠ 0) (h₂' : z₂ ≠ 0) (e₁ : ∏ a, (z₁ - p a) = ∏ a, (z₁ - q a))
    (e₂ : ∏ a, (z₂ - p a) = ∏ a, (z₂ - q a)) (z : ℂ) : ∏ a, (z - p a) = ∏ a, (z - q a) := by
  have hc (u : ℂ) (hu : ‖u‖ = 1) : u * conj u = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hu]
    simp
  simp only [Fin.prod_univ_four] at *
  set A := q 0 + q 1 + q 2 + q 3 - (p 0 + p 1 + p 2 + p 3) with hA
  set B := p 0 * p 1 + p 0 * p 2 + p 0 * p 3 + p 1 * p 2 + p 1 * p 3 + p 2 * p 3 -
    (q 0 * q 1 + q 0 * q 2 + q 0 * q 3 + q 1 * q 2 + q 1 * q 3 + q 2 * q 3) with hB
  have hC : q 0 * q 1 * q 2 + q 0 * q 1 * q 3 + q 0 * q 2 * q 3 + q 1 * q 2 * q 3 -
      (p 0 * p 1 * p 2 + p 0 * p 1 * p 3 + p 0 * p 2 * p 3 + p 1 * p 2 * p 3) =
        p 0 * p 1 * p 2 * p 3 * conj A := by
    simp only [hA, map_sub, map_add]
    linear_combination
      (-(q 1 * q 2 * q 3)) * hc _ (hq 0) - (q 0 * q 2 * q 3) * hc _ (hq 1) -
        (q 0 * q 1 * q 3) * hc _ (hq 2) - (q 0 * q 1 * q 2) * hc _ (hq 3) +
        (p 1 * p 2 * p 3) * hc _ (hp 0) + (p 0 * p 2 * p 3) * hc _ (hp 1) +
        (p 0 * p 1 * p 3) * hc _ (hp 2) + (p 0 * p 1 * p 2) * hc _ (hp 3) -
        (conj (q 0) + conj (q 1) + conj (q 2) + conj (q 3)) * h
  set C := p 0 * p 1 * p 2 * p 3 * conj A
  have key (u : ℂ) : (u - p 0) * (u - p 1) * (u - p 2) * (u - p 3) -
      (u - q 0) * (u - q 1) * (u - q 2) * (u - q 3) = u * (A * u ^ 2 + B * u + C) := by
    rw [← hC, hA, hB]
    linear_combination h
  have r₁ : A * z₁ ^ 2 + B * z₁ + C = 0 := by
    have := key z₁
    rw [e₁, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h₁'
  have r₂ : A * z₂ ^ 2 + B * z₂ + C = 0 := by
    have := key z₂
    rw [e₂, sub_self] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h₂'
  have hB' : A * (z₁ + z₂) + B = 0 := by
    have h₀ : (z₁ - z₂) * (A * (z₁ + z₂) + B) = 0 := by linear_combination r₁ - r₂
    exact (mul_eq_zero.1 h₀).resolve_left (sub_ne_zero.2 hz)
  have hC' : C = A * (z₁ * z₂) := by linear_combination r₁ - z₁ * hB'
  have hA' : A = 0 := by
    by_contra hA0
    have hn : ‖C‖ = ‖A‖ := by
      simp only [C, norm_mul, hp, one_mul, RCLike.norm_conj]
    rw [hC', norm_mul, norm_mul] at hn
    have : ‖z₁‖ * ‖z₂‖ = 1 := mul_left_cancel₀ (norm_ne_zero_iff.2 hA0) (hn.trans (mul_one _).symm)
    nlinarith [norm_nonneg z₁, norm_nonneg z₂]
  have := key z
  rw [hC', show B = 0 by simpa [hA'] using hB', hA'] at this
  exact sub_eq_zero.1 (this.trans (by ring))

/-- Property. The equation of the saddle point in terms of `exp (2 π i w)`. -/
theorem prod_exp_sub_eq {τ κ : Fin 4 → ℝ} (h : ∑ a, κ a = ∑ a, τ a + 1) {w : ℂ}
    (hw : IsPhaseSaddle τ κ w) : ∏ a, (exp (2 * π * I * w) - exp (2 * π * I * τ a)) =
      ∏ a, (exp (2 * π * I * w) - exp (2 * π * I * κ a)) := by
  have h₁ := exp_deriv_phaseFunction (τ := τ) (κ := κ) hw.2.1.ne'
  rw [hw.2.2, exp_zero] at h₁
  have h₂ : ∏ a, sin (π * (w - τ a)) ≠ 0 := fun h₂ => by simp [h₂] at h₁
  rw [eq_div_iff h₂, one_mul] at h₁
  have h₃ := prod_sin_add_prod_sin h w
  rw [h₁, neg_add_cancel] at h₃
  exact sub_eq_zero.1 ((mul_eq_zero.1 h₃.symm).resolve_left (by simp [exp_ne_zero]))

/-- Property. There is at most one saddle point, if every upper bound is larger than every lower
bound, by less than `1`, and the bounds have the sums that they have in Racah's sum. -/
theorem isPhaseSaddle_unique {τ κ : Fin 4 → ℝ} (h : ∑ a, κ a = ∑ a, τ a + 1)
    (h' : ∀ a b, κ b - τ a ∈ Ioo 0 1) {w₁ w₂ : ℂ} (h₁ : IsPhaseSaddle τ κ w₁)
    (h₂ : IsPhaseSaddle τ κ w₂) : w₁ = w₂ := by
  have hn (x : ℝ) : ‖exp (2 * π * I * x)‖ = 1 := by
    rw [show 2 * π * I * x = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
  have hz (w : ℂ) (hw : 0 < w.im) : ‖exp (2 * π * I * w)‖ < 1 := by
    rw [norm_exp, Real.exp_lt_one_iff]
    have : (2 * π * I * w).re = -(2 * π * w.im) := by simp
    rw [this, neg_lt_zero]
    positivity
  obtain ⟨x, hx, hx'⟩ : ∃ x, (∀ a, τ a < x) ∧ ∀ b, x < κ b := by
    obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ τ Finset.univ_nonempty
    obtain ⟨b, -, hb⟩ := Finset.exists_min_image Finset.univ κ Finset.univ_nonempty
    obtain ⟨x, hx⟩ := exists_between (sub_pos.1 (h' a b).1)
    exact ⟨x, fun c => (ha c (Finset.mem_univ c)).trans_lt hx.1,
      fun c => hx.2.trans_le (hb c (Finset.mem_univ c))⟩
  have hexp : exp (2 * π * I * w₁) = exp (2 * π * I * w₂) := by
    by_contra hne
    have key := prod_sub_eq_of_eq (fun a => hn (τ a)) (fun a => hn (κ a)) ?_ hne (hz _ h₁.2.1)
      (hz _ h₂.2.1) (exp_ne_zero _) (exp_ne_zero _) (prod_exp_sub_eq h h₁) (prod_exp_sub_eq h h₂)
      (exp (2 * π * I * x))
    · have h₃ := prod_sin_add_prod_sin h x
      rw [key, sub_self, mul_zero] at h₃
      have hpos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : 0 < Real.sin (π * y) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
          (mul_lt_of_lt_one_right Real.pi_pos h1)
      have h₄ : 0 < ∏ a, Real.sin (π * (x - τ a)) + ∏ a, Real.sin (π * (κ a - x)) :=
        add_pos (Finset.prod_pos fun a _ => hpos (by linarith [hx a])
          (by linarith [hx' a, (h' a a).2])) (Finset.prod_pos fun a _ => hpos (by linarith [hx' a])
            (by linarith [hx a, (h' a a).2]))
      refine h₄.ne' ?_
      exact_mod_cast h₃
    · rw [← exp_sum, ← exp_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        show ∑ a, (κ a : ℂ) = ∑ a, (τ a : ℂ) + 1 by exact_mod_cast h, mul_add, mul_one,
        exp_add, exp_two_pi_mul_I, mul_one]
  obtain ⟨n, hn'⟩ := exp_eq_exp_iff_exists_int.1 hexp
  have h₃ : w₁ = w₂ + n := by
    have : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    exact mul_left_cancel₀ this (by linear_combination hn')
  have h₄ : w₁.re = w₂.re + n := by simp [h₃]
  obtain ⟨a₁, b₁, h₅⟩ := h₁.1
  obtain ⟨a₂, b₂, h₆⟩ := h₂.1
  have h₇ : n = 0 := by
    have : -1 < (n : ℝ) := by linarith [h₅.1, h₆.2, (h' a₁ b₂).2]
    have : (n : ℝ) < 1 := by linarith [h₅.2, h₆.1, (h' a₂ b₁).2]
    have : -1 < n := by exact_mod_cast ‹-1 < (n : ℝ)›
    have : n < 1 := by exact_mod_cast ‹(n : ℝ) < 1›
    omega
  simpa [h₇] using h₃

/-- Property. The bounds in Racah's sum for six labels, divided by `r`, are the face sums and, with
`1`, the quadrilateral sums. They have these sums. -/
theorem sum_bounds (l : Fin 6 → ℝ) :
    ∑ a, (Fin.snoc (quadSum l) 1 : Fin 4 → ℝ) a = ∑ a, faceSum l a + 1 := by
  simp [Fin.sum_univ_castSucc (n := 3), Fin.sum_univ_three, faceSum, quadSum]
  ring

/-- Property. The saddle point `w` for six labels gives a saddle point `exp (-2 π i w)` of Murakami
and Yano. -/
theorem eval_murakamiYanoPolynomial_eq_zero {l : Fin 6 → ℝ} {w : ℂ}
    (hw : IsPhaseSaddle (faceSum l) (Fin.snoc (quadSum l) 1) w) :
    (murakamiYanoPolynomial fun e => -exp (2 * π * I * l e)).eval (exp (-(2 * π * I * w))) = 0 := by
  have h := prod_exp_sub_eq (sum_bounds l) hw
  have h' := congrArg (Polynomial.eval (exp (-(2 * π * I * w))))
    (Sanity.murakamiYanoPolynomial_mul_X fun e => -exp (2 * π * I * l e))
  have hz (x : ℂ) : 1 - x * exp (-(2 * π * I * w)) =
      exp (-(2 * π * I * w)) * (exp (2 * π * I * w) - x) := by
    rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_comm x]
  rw [Fin.prod_univ_four, Fin.prod_univ_castSucc, Fin.prod_univ_three] at h
  simp only [Fin.snoc_castSucc, Fin.snoc_last, faceSum, quadSum, Matrix.cons_val, ofReal_add,
    mul_add, exp_add, ofReal_one, mul_one, exp_two_pi_mul_I] at h
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_X, Polynomial.eval_C, mul_neg, neg_mul, neg_neg, ← sub_eq_add_neg]
    at h'
  refine (mul_eq_zero.1 (h'.trans ?_)).resolve_right (exp_ne_zero _)
  rw [hz, hz, hz, hz, hz, hz, hz]
  have := hz 1
  rw [one_mul] at this
  rw [this]
  linear_combination exp (-(2 * π * I * w)) ^ 4 * h

end SaddlePoint

section Example

/-- The argument of the sine at the saddle point of the example. -/
theorem arg_sin_example :
    arg (sin (π * ((1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I))) = π / 8 := by
  set a := Real.log 2 / 4 with ha
  have hE : Real.exp a ^ 2 = √2 := by
    rw [← Real.exp_nat_mul, Real.sqrt_eq_rpow, Real.rpow_def_of_pos two_pos]
    congr 1
    rw [ha]
    push_cast
    ring
  have hE0 := Real.exp_pos a
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hc : Real.cos (π / 8) ^ 2 = 1 / 2 + √2 / 4 := by
    rw [Real.cos_sq, show 2 * (π / 8) = π / 4 by ring, Real.cos_pi_div_four]
    ring
  have hs : Real.sin (π / 8) ^ 2 = 1 / 2 - √2 / 4 := by
    rw [Real.sin_sq, hc]
    ring
  have key : Real.sin (π / 8) ^ 2 * Real.cosh a = Real.cos (π / 8) ^ 2 * Real.sinh a := by
    rw [hs, hc, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
    field_simp
    rw [hE]
    linear_combination (-4 : ℝ) * h2
  have hcpos : 0 < Real.cos (π / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hspos : 0 < Real.sin (π / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have e : sin (π * ((1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I)) =
      ((Real.sin (π / 8) * Real.cosh a / Real.cos (π / 8) : ℝ) : ℂ) *
        (cos (π / 8 : ℝ) + sin (π / 8 : ℝ) * I) := by
    have h : (π * ((1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) : ℂ) =
        ((π / 8 : ℝ) : ℂ) + (a : ℝ) * I := by
      rw [ha]
      push_cast
      field_simp
    have h₁ : Real.sin (π / 8) * Real.cosh a / Real.cos (π / 8) * Real.cos (π / 8) =
        Real.sin (π / 8) * Real.cosh a := div_mul_cancel₀ _ hcpos.ne'
    have h₂ : Real.sin (π / 8) * Real.cosh a / Real.cos (π / 8) * Real.sin (π / 8) =
        Real.cos (π / 8) * Real.sinh a := by
      rw [div_mul_eq_mul_div, div_eq_iff hcpos.ne']
      linear_combination key
    rw [h, sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh, mul_add,
      ← mul_assoc, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, ← ofReal_mul, h₁, h₂]
  rw [e, arg_mul_cos_add_sin_mul_I (by positivity)
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩]

/-- The real part of a complex number. -/
theorem re_add_mul_I (x y : ℝ) : (x + y * I : ℂ).re = x := by simp

/-- The imaginary part of a complex number. -/
theorem im_add_mul_I (x y : ℝ) : (x + y * I : ℂ).im = y := by simp

/-- The imaginary part of the saddle point of the example is positive. -/
theorem log_two_div_pos : 0 < Real.log 2 / (4 * π) :=
  div_pos (Real.log_pos one_lt_two) (by positivity)

/-- The derivative of the phase function at the saddle point of the example. -/
theorem pi_mul_I_sub_add_eq_zero {v : ℂ} (hv : v = (1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) :
    π * I - ∑ _a : Fin 4, logSine v + ∑ _a : Fin 4, logSine (conj v) = 0 := by
  have hre : v.re = 1 / 8 := by rw [hv, re_add_mul_I]
  have him : v.im ≠ 0 := by rw [hv, im_add_mul_I]; exact log_two_div_pos.ne'
  have h₁ : (logSine v).im = π / 8 := by
    rw [logSine_eq_log_sin (by rw [hre]; norm_num) (by rw [hre]; norm_num), log_im, hv,
      arg_sin_example]
  have h₂ : conj (logSine v) = logSine v - 2 * (logSine v).im * I := by
    apply Complex.ext <;> simp
    ring
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, logSine_conj him,
    h₂, h₁]
  push_cast
  ring

/-- Example. For the lower bounds `3 / 4` and the upper bounds `1` the number
`7 / 8 + i log 2 / (4 π)` is the saddle point. -/
theorem isPhaseSaddle_example : IsPhaseSaddle (fun _ => 3 / 4) (fun _ => 1)
    ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) := by
  refine ⟨⟨0, 0, ?_⟩, ?_, ?_⟩
  · rw [re_add_mul_I]
    norm_num
  · rw [im_add_mul_I]
    exact log_two_div_pos
  · rw [(hasDerivAt_phaseFunction (by rw [im_add_mul_I]; exact log_two_div_pos.ne')).deriv,
      ← pi_mul_I_sub_add_eq_zero rfl]
    congr 4 <;> funext _ <;> congr 1
    · push_cast
      ring
    · simp only [map_add, map_mul, conj_ofReal, conj_I]
      push_cast
      ring

/-- Value. In the example the value of the phase function at the saddle point has the imaginary part
`7 π / 8`. -/
theorem im_phaseFunction_example {w : ℂ} (hw : IsPhaseSaddle (fun _ => 3 / 4) (fun _ => 1) w) :
    (phaseFunction (fun _ => 3 / 4) (fun _ => 1) w).im = 7 * π / 8 := by
  rw [isPhaseSaddle_unique (by simp; norm_num) (by norm_num) hw isPhaseSaddle_example,
    phaseFunction]
  set v : ℂ := (1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I with hv
  have h₁ : ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I - (3 / 4 : ℝ) : ℂ) = v := by
    rw [hv]
    push_cast
    ring
  have h₂ : ((1 : ℝ) - ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) : ℂ) = conj v := by
    rw [hv, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I]
    push_cast
    ring
  have h₃ : (π * I * ((7 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) : ℂ) =
      ((-(Real.log 2 / 4) : ℝ) : ℂ) + ((7 * π / 8 : ℝ) : ℂ) * I := by
    push_cast
    field_simp
    linear_combination (8 * Real.log 2 : ℂ) * I_sq
  have h₅ := logSineIntegral_conj (v := v) (by rw [hv, im_add_mul_I]; exact log_two_div_pos.ne')
  simp only [h₁, h₂, h₃, h₅, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [sub_im, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]
  have h₄ (z : ℂ) : ((4 : ℕ) * z).im = 4 * z.im := by simp
  rw [h₄, h₄, conj_im]
  ring

/-- Example. These are the bounds for the six labels `1 / 4`. -/
theorem bounds_example (a : Fin 4) (b : Fin 3) :
    faceSum (fun _ => (1 / 4 : ℝ)) a = 3 / 4 ∧ quadSum (fun _ => (1 / 4 : ℝ)) b = 1 := by
  fin_cases a <;> fin_cases b <;> simp [faceSum, quadSum] <;> norm_num

/-- Failure. For the lower bounds `0` and the upper bounds `1` there is no saddle point. -/
theorem not_isPhaseSaddle (w : ℂ) : ¬ IsPhaseSaddle (fun _ => 0) (fun _ => 1) w := by
  rintro ⟨-, h, h'⟩
  rw [(hasDerivAt_phaseFunction h.ne').deriv] at h'
  simp [logSine_one_sub h.ne'] at h'

/-- Failure. A critical point in the lower half plane is no saddle point. -/
theorem not_isPhaseSaddle_of_im_neg :
    deriv (phaseFunction (fun _ => 0) (fun _ => 7 / 4))
      ((7 / 8 : ℝ) - (Real.log 2 / (4 * π) : ℝ) * I) = 0 ∧
    ¬ IsPhaseSaddle (fun _ => 0) (fun _ => 7 / 4)
      ((7 / 8 : ℝ) - (Real.log 2 / (4 * π) : ℝ) * I) := by
  have him : ((7 / 8 : ℝ) - (Real.log 2 / (4 * π) : ℝ) * I : ℂ).im = -(Real.log 2 / (4 * π)) := by
    rw [sub_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_sub]
  have h := log_two_div_pos
  constructor
  · set v : ℂ := (1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I with hv
    have hv' : v.im ≠ 0 := by rw [hv, im_add_mul_I]; exact h.ne'
    rw [(hasDerivAt_phaseFunction (by rw [him]; exact (neg_neg_of_pos h).ne)).deriv,
      ← pi_mul_I_sub_add_eq_zero hv, ← logSine_one_sub hv',
      ← logSine_one_sub (u := conj v) (by simpa using hv')]
    congr 4 <;> funext _ <;> congr 1
    · rw [hv]
      push_cast
      ring
    · simp only [hv, map_add, map_mul, conj_ofReal, conj_I]
      push_cast
      ring
  · rintro ⟨-, h', -⟩
    rw [him, neg_pos] at h'
    exact lt_asymm h h'

/-- Failure. If `1` is added to the saddle point of the example, the result is a critical point in
the upper half plane, but no saddle point. -/
theorem not_isPhaseSaddle_add_one :
    deriv (phaseFunction (fun _ => 3 / 4) (fun _ => 1))
      ((15 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) = 0 ∧
    ¬ IsPhaseSaddle (fun _ => 3 / 4) (fun _ => 1)
      ((15 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) := by
  constructor
  · set v : ℂ := (1 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I with hv
    have him : 0 < v.im := by
      rw [hv, im_add_mul_I]
      exact log_two_div_pos
    have h₁ : ((15 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I - (3 / 4 : ℝ) : ℂ) = v + 1 := by
      rw [hv]
      push_cast
      ring
    have h₂ : ((1 : ℝ) - ((15 / 8 : ℝ) + (Real.log 2 / (4 * π) : ℝ) * I) : ℂ) = conj (v - 1) := by
      simp only [hv, map_sub, map_one, map_add, map_mul, conj_ofReal, conj_I]
      push_cast
      ring
    have h₃ : logSine (v - 1) = logSine v + π * I := by
      have := logSine_add_one (u := v - 1) (by simpa using him)
      rw [sub_add_cancel] at this
      rw [this, sub_add_cancel]
    rw [(hasDerivAt_phaseFunction (by rw [im_add_mul_I]; exact log_two_div_pos.ne')).deriv,
      ← pi_mul_I_sub_add_eq_zero hv]
    simp only [h₁, h₂, logSine_add_one him, logSine_conj (u := v - 1) (by simpa using him.ne'), h₃,
      logSine_conj him.ne', map_add, map_mul, conj_ofReal, conj_I, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rintro ⟨⟨a, b, h⟩, -⟩
    rw [re_add_mul_I] at h
    norm_num at h

end Example

end Published.SixJ.PhaseFunctionSanity
