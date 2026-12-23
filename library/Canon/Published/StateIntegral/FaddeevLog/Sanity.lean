/-
Tests for the logarithm of Faddeev's quantum dilogarithm.
-/
import Canon.Lemmas.StateIntegral.Inversion
import Canon.Lemmas.StateIntegral.PhiFunctionalEquation
import Canon.Published.StateIntegral.FaddeevLog

/-!
# The logarithm of Faddeev's quantum dilogarithm: tests

* Its exponential is `Complex.faddeevPhi`, and it tends to zero to the left.
* It does not depend on the line of integration, and is the same for `b` and `b⁻¹`.
* Its value at the origin and its inversion formula, as identities of logarithms.
* At a rational point it is the integral with `sinh (πMw) sinh (πNw)`.
-/

namespace Published.StateIntegral

open Complex MeasureTheory Filter Topology _root_.StateIntegral

/-- Any line above the origin and below the other poles can be used. -/
theorem faddeevLog_eq_line {b c : ℝ} (hb : 0 < b) (hc : 0 < c) (hc' : c < Real.pi * min b b⁻¹)
    {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    faddeevLog b z = ∫ t : ℝ, exp (-2 * I * z * (t + c * I)) /
      (4 * sinh (b * (t + c * I)) * sinh ((t + c * I) / b) * (t + c * I)) := by
  have h {c : ℝ} (hc : 0 < c) (hc' : c < Real.pi * min b b⁻¹) : IsPhiHeight b c := by
    refine ⟨hc.ne', ?_, ?_⟩ <;> rw [abs_of_pos hc]
    · calc c * b < Real.pi * b⁻¹ * b := mul_lt_mul_of_pos_right (hc'.trans_le
            (mul_le_mul_of_nonneg_left (min_le_right _ _) Real.pi_pos.le)) hb
        _ = Real.pi := by field_simp
    · rw [div_lt_iff₀ hb]
      exact hc'.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) Real.pi_pos.le)
  have hm : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
  exact integral_phiKernel_height_eq hb (h hm (by nlinarith [Real.two_le_pi])) hm (h hc hc') hc hz

/-- The integral in terms of the integrand of the library. -/
theorem faddeevLog_eq_phiLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    faddeevLog b z = phiLog b z := by
  have hm : 0 < min b b⁻¹ := lt_min hb (inv_pos.2 hb)
  exact faddeevLog_eq_line hb (c := Real.pi * min b b⁻¹ / 2) (by positivity)
    (half_lt_self (by positivity)) hz

/-- The exponential of the logarithm is Faddeev's quantum dilogarithm. -/
theorem exp_faddeevLog {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    exp (faddeevLog b z) = faddeevPhi b z := by
  rw [faddeevLog_eq_phiLog hb hz]
  exact (faddeevPhi_eq hb hz).symm

/-- The logarithm tends to zero as the argument moves to the left. -/
theorem tendsto_faddeevLog {b : ℝ} (hb : 0 < b) {d : ℂ} (hd : |d.im| < (b + b⁻¹) / 2) :
    Tendsto (fun r : ℝ => faddeevLog b (-(r : ℂ) + d)) atTop (𝓝 0) :=
  (tendsto_phiLog hb hd).congr fun r => (faddeevLog_eq_phiLog hb (by simpa using hd)).symm

/-- The parameters `b` and `b⁻¹` have the same function. -/
theorem faddeevLog_inv (b : ℝ) (z : ℂ) : faddeevLog b⁻¹ z = faddeevLog b z := by
  simp only [faddeevLog, inv_inv, min_comm b⁻¹ b, ofReal_inv, div_inv_eq_mul]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only
  congr 1
  ring_nf

/-- The inversion formula `log Φ(z) + log Φ(-z) = πi z² + πi (b² + b⁻²) / 12`. -/
theorem faddeevLog_add_neg {b : ℝ} (hb : 0 < b) {z : ℂ} (hz : |z.im| < (b + b⁻¹) / 2) :
    faddeevLog b z + faddeevLog b (-z) =
      Real.pi * I * z ^ 2 + Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 12 := by
  rw [faddeevLog_eq_phiLog hb hz, faddeevLog_eq_phiLog hb (by simpa using hz)]
  exact integral_phiKernel_add_neg hb hz

/-- The value at the origin; for `b = 1` it is `πi / 12`. -/
theorem faddeevLog_zero {b : ℝ} (hb : 0 < b) :
    faddeevLog b 0 = Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24 ∧
      faddeevLog 1 0 = Real.pi * I / 12 := by
  have h {b : ℝ} (hb : 0 < b) :
      faddeevLog b 0 = Real.pi * I * ((b : ℂ) ^ 2 + ((b : ℂ) ^ 2)⁻¹) / 24 := by
    have h := faddeevLog_add_neg hb (z := 0) (by simp; positivity)
    rw [neg_zero] at h
    linear_combination h / 2
  refine ⟨h hb, ?_⟩
  rw [h one_pos]
  push_cast
  ring

/-- At a rational point, `b = √(M / N)` and `z = x / (2π√(M N))`, the hyperbolic sines are those of
`πMw` and `πNw`. -/
theorem faddeevLog_rational {M N : ℕ} (hM : 0 < M) (hN : 0 < N) {x : ℂ}
    (hx : |x.im| < Real.pi * (M + N)) {ε : ℝ} (hε : 0 < ε) (hεM : ε * M < 1) (hεN : ε * N < 1) :
    faddeevLog (√(M / N)) (x / (2 * Real.pi * √(M * N))) =
      ∫ t : ℝ, exp (-I * x * (t + ε * I)) /
        (4 * sinh (Real.pi * M * (t + ε * I)) * sinh (Real.pi * N * (t + ε * I)) *
          (t + ε * I)) := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  set b : ℝ := √(M / N) with hb
  set s : ℝ := √(M * N) with hs
  have hb0 : 0 < b := Real.sqrt_pos.2 (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hbs : b * s = M := by
    rw [hb, hs, ← Real.sqrt_mul (by positivity)]
    rw [show (M : ℝ) / N * (M * N) = M ^ 2 by field_simp]
    exact Real.sqrt_sq hM'.le
  have hsb : s / b = N := by
    rw [hb, hs, ← Real.sqrt_div (by positivity)]
    rw [show (M : ℝ) * N / (M / N) = N ^ 2 by field_simp]
    exact Real.sqrt_sq hN'.le
  have hp : 0 < Real.pi * s := by positivity
  have hz : |(x / (2 * Real.pi * s)).im| < (b + b⁻¹) / 2 := by
    have e : (x / (2 * Real.pi * s)).im = x.im / (2 * Real.pi * s) := by
      rw [← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, div_ofReal_im]
    rw [e, abs_div, abs_of_pos (show 0 < 2 * Real.pi * s by positivity),
      div_lt_iff₀ (by positivity)]
    calc |x.im| < Real.pi * (b * s + s / b) := by rwa [hbs, hsb]
      _ = (b + b⁻¹) / 2 * (2 * Real.pi * s) := by field_simp
  have hc : Real.pi * s * ε < Real.pi * min b b⁻¹ := by
    rw [mul_assoc, mul_lt_mul_iff_right₀ Real.pi_pos, lt_min_iff]
    constructor
    · rw [← hsb] at hεN
      field_simp at hεN
      linarith
    · rw [← hbs] at hεM
      field_simp
      linarith
  rw [faddeevLog_eq_line hb0 (c := Real.pi * s * ε) (by positivity) hc hz]
  set g : ℝ → ℂ := fun t => exp (-2 * I * (x / (2 * Real.pi * s)) *
      (t + (Real.pi * s * ε : ℝ) * I)) / (4 * sinh (b * (t + (Real.pi * s * ε : ℝ) * I)) *
        sinh ((t + (Real.pi * s * ε : ℝ) * I) / b) * (t + (Real.pi * s * ε : ℝ) * I)) with hg
  have h := Measure.integral_comp_mul_left g (Real.pi * s)
  rw [abs_of_pos (inv_pos.2 hp), eq_inv_smul_iff₀ hp.ne', ← integral_smul] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun t => ?_)
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have hs1 : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs0.ne'
  have hb1 : (b : ℂ) ≠ 0 := ofReal_ne_zero.2 hb0.ne'
  have hM1 : (M : ℂ) = b * s := by exact_mod_cast hbs.symm
  have hN1 : (N : ℂ) = s / b := by exact_mod_cast hsb.symm
  have hw : ((Real.pi * s * t : ℝ) : ℂ) + (Real.pi * s * ε : ℝ) * I =
      Real.pi * s * (t + ε * I) := by
    push_cast
    ring
  simp only [hg, hw, Complex.real_smul]
  rw [show (b : ℂ) * (Real.pi * s * (t + ε * I)) = Real.pi * M * (t + ε * I) by rw [hM1]; ring,
    show (Real.pi : ℂ) * s * (t + ε * I) / b = Real.pi * N * (t + ε * I) by rw [hN1]; ring,
    show -2 * I * (x / (2 * Real.pi * s)) * (Real.pi * s * (t + ε * I)) = -I * x * (t + ε * I) by
      field_simp]
  push_cast
  field_simp

end Published.StateIntegral
