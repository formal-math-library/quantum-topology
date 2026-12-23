import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint

/-!
# The two difference equations of the quantum dilogarithm of a real level

The weight of `levelDilog L` decays like `exp (-(1 + 1 / L) |s|)`, so the integral converges on
the strip `-1/(2L) < Re t < 1 + 1/(2L)`.  On it the difference equation with step `1/L` holds at
every midpoint of the strip `0 < Re t < 1`, and the dual equation, with step `1`, gives
`log (1 + exp (2 π i L t))` for `|Re t| < 1/(2L)`.

## Main results

* `VolumeConjecture.ModularityAux.integral_horizontal_eq`: a line of integration may be moved
  across a strip of exponential decay.
* `VolumeConjecture.ModularityAux.levelDilog_sub_of_mem_strip`: the difference equation.
* `VolumeConjecture.ModularityAux.levelDilog_sub_levelDilog_add_one`: the dual equation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Canon.QuantumDilog
open scoped Real

namespace VolumeConjecture.ModularityAux

open Expansion

/-- The integrals over the two sides of a strip of holomorphy and exponential decay agree. -/
theorem integral_horizontal_eq {f : ℂ → ℂ} {a b C κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    (hf : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → DifferentiableAt ℂ f z)
    (hbound : ∀ z : ℂ, a ≤ z.im → z.im ≤ b → ‖f z‖ ≤ C * Real.exp (-(κ * |z.re|))) :
    ∫ x : ℝ, f (x + a * I) = ∫ x : ℝ, f (x + b * I) := by
  have hint : ∀ c, a ≤ c → c ≤ b → Integrable fun x : ℝ => f (x + c * I) := fun c h1 h2 =>
    ((integrable_exp_neg_mul_abs hκ).const_mul C).mono'
      (continuous_iff_continuousAt.2 fun x => (hf _ (by simpa) (by simpa)).continuousAt.comp
        (f := fun x : ℝ => (x : ℂ) + c * I) (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun x => by simpa using hbound (x + c * I) (by simpa) (by simpa))
  have hzero : ∀ T, 0 ≤ T → rectIntegral f a b T = 0 := fun T hT => by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f (-T + a * I) (T + b * I)
      fun z hz => by
        have hz' : a ≤ z.im ∧ z.im ≤ b := by simpa [Set.uIcc_of_le hab] using hz.2
        exact (hf z hz'.1 hz'.2).differentiableWithinAt
    simpa [rectIntegral] using h
  refine sub_eq_zero.1 (tendsto_nhds_unique (tendsto_rectIntegral (hint a le_rfl hab)
    (hint b hab le_rfl) (B := fun x => C * Real.exp (-(κ * x))) ?_ ?_)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun T hT => (hzero T hT).symm)))
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx y hy
    rw [Set.uIoc_of_le hab] at hy
    exact ⟨by simpa [abs_of_nonneg hx] using
        hbound (x + y * I) (by simp [hy.1.le]) (by simpa using hy.2),
      by simpa [abs_of_nonneg hx] using
        hbound (-x + y * I) (by simp [hy.1.le]) (by simpa using hy.2)⟩
  · simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ))).const_mul C

variable {L : ℝ}

/-- The integral of level `L` converges on the strip `-1/(2L) < Re t < 1 + 1/(2L)`. -/
theorem integrable_levelIntegrand (hL : 1 ≤ L) {t : ℂ} (h1 : -(1 / (2 * L)) < t.re)
    (h2 : t.re < 1 + 1 / (2 * L)) :
    Integrable fun s : ℝ => exp ((2 * t - 1) * contour s) * levelWeight L s := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  obtain ⟨k, hk, hsinh⟩ := exists_mul_exp_le_norm_sinh (a := π / 2 / L) (b := π / 2)
    (by positivity) (half_lt_self Real.pi_pos)
  set κ := 1 + 1 / L - |2 * t.re - 1| with hκdef
  have hinv : 2 * (1 / (2 * L)) = 1 / L := by field_simp
  have hκ : 0 < κ := sub_pos.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
  refine ((integrable_exp_neg_mul_abs hκ).const_mul (Real.exp (-(π * t.im)) / (2 * k))).mono'
    ((Continuous.mul (by unfold contour; fun_prop)
      (levelWeight_props hL).1).aestronglyMeasurable) (Eventually.of_forall fun s => ?_)
  have hs : k * Real.exp (|s| / L) ≤ ‖sinh (contour s / L)‖ := by
    have him : (contour s / L).im = π / 2 / L := by simp [contour, Complex.div_ofReal_im]
    simpa [contour, Complex.div_ofReal_re, abs_div, abs_of_pos hL0] using
      hsinh (contour s / L) him.ge (him.trans_le (div_le_self (by positivity) hL))
  have hcosh : Real.exp |s| / 2 ≤ Real.cosh s := by
    rw [← Real.cosh_abs, Real.cosh_eq]
    linarith [Real.exp_pos (-|s|)]
  have hw : ‖levelWeight L s‖ ≤ (4 * (Real.exp |s| / 2) * (k * Real.exp (|s| / L)))⁻¹ := by
    rw [levelWeight, norm_inv, norm_mul, norm_mul, norm_mul, sinh_contour, norm_mul, norm_I,
      one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s),
      show ‖(4 : ℂ)‖ = 4 by norm_num]
    refine inv_anti₀ (by positivity) ?_
    gcongr
    exact le_mul_of_one_le_right (by norm_num) (one_le_norm_contour s)
  rw [norm_mul, norm_exp_contour]
  refine (mul_le_mul (Real.exp_le_exp.2 (sub_le_sub_right ((le_abs_self _).trans_eq
    (abs_mul _ _)) _)) hw (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [hκdef, show -((1 + 1 / L - |2 * t.re - 1|) * |s|) =
      |2 * t.re - 1| * |s| - |s| - |s| / L by ring, sub_eq_add_neg (|2 * t.re - 1| * |s|)]
  simp only [sub_eq_add_neg, Real.exp_add, Real.exp_neg]
  field_simp
  ring

/-- The difference equation at every point of the strip `0 < Re t < 1`. -/
theorem levelDilog_sub_of_mem_strip (hL : 1 ≤ L) {t : ℂ} (h1 : 0 < t.re) (h2 : t.re < 1) :
    levelDilog L (t - 1 / (2 * L)) - levelDilog L (t + 1 / (2 * L)) =
      log (1 - exp (2 * π * I * t)) := by
  have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans_le hL).ne'
  have hc : (1 / (2 * (L : ℂ))).re = 1 / (2 * L) := by
    rw [show (1 / (2 * (L : ℂ))) = ((1 / (2 * L) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  have he : 0 < 1 / (2 * L) := by positivity
  rw [← logIntegral_eq h1 h2, levelDilog, levelDilog, sechIntegral, sechIntegral, sechIntegral,
    ← integral_sub
      (integrable_levelIntegrand hL (by rw [sub_re, hc]; linarith) (by rw [sub_re, hc]; linarith))
      (integrable_levelIntegrand hL (by rw [add_re, hc]; linarith) (by rw [add_re, hc]; linarith))]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [levelWeight, logWeight]
  rw [show (2 * (t - 1 / (2 * L)) - 1) * contour s = (2 * t - 1) * contour s + -(contour s / L) by
      field_simp; ring,
    show (2 * (t + 1 / (2 * L)) - 1) * contour s = (2 * t - 1) * contour s + contour s / L by
      field_simp; ring, exp_add, exp_add]
  have hs := sinh_contour_div_ne_zero hL s
  have hs2 : sinh (contour s) ≠ 0 := by
    rw [sinh_contour]
    exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.cosh_pos s).ne')
  have := contour_ne_zero s
  field_simp
  rw [sinh.eq_def (contour s / L)]
  ring

/-- The dual difference equation: a step `1` of the argument. -/
theorem levelDilog_sub_levelDilog_add_one (hL : 1 ≤ L) {t : ℂ} (ht : |t.re| < 1 / (2 * L)) :
    levelDilog L t - levelDilog L (t + 1) = log (1 - exp (2 * π * I * (L * t + 1 / 2))) := by
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL0.ne'
  have hπ := Real.pi_pos
  obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
  have hinv : 2 * (1 / (2 * L)) = 1 / L := by field_simp
  set f : ℂ → ℂ := fun z => -(exp (2 * t * z) / (2 * z * sinh (z / L))) with hf
  obtain ⟨k, hk, hsinh⟩ := exists_mul_exp_le_norm_sinh (a := π / 2 / L) (b := π / 2)
    (by positivity) (half_lt_self hπ)
  have hden : ∀ z : ℂ, π / 2 ≤ z.im → z.im ≤ L * (π / 2) →
      π / 2 ≤ ‖z‖ ∧ k * Real.exp (|z.re| / L) ≤ ‖sinh (z / L)‖ := fun z h1 h2 => by
    refine ⟨h1.trans ((le_abs_self _).trans (abs_im_le_norm z)), ?_⟩
    have h := hsinh (z / L) (by rw [div_ofReal_im]; gcongr)
      (by rw [div_ofReal_im, div_le_iff₀' hL0]; exact h2)
    rwa [div_ofReal_re, abs_div, abs_of_pos hL0] at h
  have hline : ∫ x : ℝ, f (x + (π / 2 : ℝ) * I) = ∫ x : ℝ, f (x + (L * (π / 2) : ℝ) * I) := by
    refine integral_horizontal_eq (C := Real.exp (L * π * |t.im|) / (π * k))
      (κ := 1 / L - 2 * |t.re|) (le_mul_of_one_le_left (by positivity) hL) (by linarith) ?_ ?_
    · intro z h1 h2
      obtain ⟨hz, hs⟩ := hden z h1 h2
      have hz0 : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (half_pos hπ) hz)
      have hs0 : sinh (z / L) ≠ 0 :=
        norm_pos_iff.1 (lt_of_lt_of_le (mul_pos hk (Real.exp_pos _)) hs)
      have hne : 2 * z * sinh (z / L) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hz0) hs0
      rw [hf]
      exact ((by fun_prop : DifferentiableAt ℂ (fun w => exp (2 * t * w)) z).fun_div
        (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => 2 * w * sinh (w / L)) z) hne).fun_neg
    · intro z h1 h2
      obtain ⟨hz, hs⟩ := hden z h1 h2
      have hnum : ‖exp (2 * t * z)‖ ≤ Real.exp (2 * |t.re| * |z.re| + L * π * |t.im|) := by
        rw [norm_exp, Real.exp_le_exp]
        have h3 := le_abs_self (t.re * z.re)
        have h4 := neg_le_abs (t.im * z.im)
        rw [abs_mul] at h3 h4
        rw [abs_of_pos (lt_of_lt_of_le (half_pos hπ) h1)] at h4
        simp
        nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg t.im)]
      calc ‖f z‖ = ‖exp (2 * t * z)‖ / (2 * ‖z‖ * ‖sinh (z / L)‖) := by
            simp [hf]
        _ ≤ Real.exp (2 * |t.re| * |z.re| + L * π * |t.im|) /
              (2 * (π / 2) * (k * Real.exp (|z.re| / L))) := by gcongr
        _ = _ := by
            rw [show -((1 / L - 2 * |t.re|) * |z.re|) = 2 * |t.re| * |z.re| + -(|z.re| / L) by ring,
              Real.exp_add, Real.exp_add, Real.exp_neg]
            field_simp
  have hhalf : L * (1 / (2 * L)) = 1 / 2 := by field_simp
  have hre : ((L : ℂ) * t + 1 / 2).re = L * t.re + 1 / 2 := by simp
  rw [← logIntegral_eq (t := L * t + 1 / 2) (hre ▸ by nlinarith [mul_lt_mul_of_pos_left ht1 hL0])
    (hre ▸ by nlinarith [mul_lt_mul_of_pos_left ht2 hL0]),
    levelDilog, levelDilog, sechIntegral, sechIntegral, sechIntegral,
    ← integral_sub
      (integrable_levelIntegrand hL ht1 (by linarith))
      (integrable_levelIntegrand hL (by rw [add_re, one_re]; linarith)
        (by rw [add_re, one_re]; linarith))]
  calc ∫ s : ℝ, (exp ((2 * t - 1) * contour s) * levelWeight L s -
        exp ((2 * (t + 1) - 1) * contour s) * levelWeight L s)
      = ∫ s : ℝ, f (s + (π / 2 : ℝ) * I) := by
        refine integral_congr_ae (Eventually.of_forall fun s => ?_)
        have hc : (s : ℂ) + (π / 2 : ℝ) * I = contour s := by simp [contour]
        have hs := sinh_contour_div_ne_zero hL s
        have hs2 : sinh (contour s) ≠ 0 := by
          rw [sinh_contour]
          exact mul_ne_zero I_ne_zero (ofReal_ne_zero.2 (Real.cosh_pos s).ne')
        have := contour_ne_zero s
        simp only [hf, hc, levelWeight]
        rw [show (2 * t - 1) * contour s = 2 * t * contour s + -contour s by ring,
          show (2 * (t + 1) - 1) * contour s = 2 * t * contour s + contour s by ring, exp_add,
          exp_add]
        field_simp
        rw [sinh.eq_def (contour s)]
        ring
    _ = L • ∫ u : ℝ, f ((L * u : ℝ) + (L * (π / 2) : ℝ) * I) := by
        rw [hline, Measure.integral_comp_mul_left (fun x : ℝ => f (x + (L * (π / 2) : ℝ) * I)),
          smul_smul, abs_of_pos (inv_pos.2 hL0), mul_inv_cancel₀ hL0.ne', one_smul]
    _ = _ := by
        rw [← integral_smul]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        have hc : ((L * u : ℝ) : ℂ) + (L * (π / 2) : ℝ) * I = L * contour u := by
          simp [contour]; ring
        have := contour_ne_zero u
        simp only [hc, hf, logWeight, Complex.real_smul]
        rw [mul_div_cancel_left₀ _ hLC,
          show (2 * (L * t + 1 / 2) - 1) * contour u = 2 * t * (L * contour u) by ring]
        field_simp

end VolumeConjecture.ModularityAux

end
