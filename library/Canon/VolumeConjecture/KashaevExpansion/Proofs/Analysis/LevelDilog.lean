import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.QuantumDilogarithm

/-!
# Faddeev's quantum dilogarithm of a real level

For a real level `L ≥ 1` the integral `levelDilog L` satisfies the same difference equation as at
a natural level, so it interpolates the products `∏_{j < m} (1 - exp (2 π i (j + 1) / L))` for
`2 m + 1 < 2 L`.  At `L = r / 2` these are the products `(q)_m` at `q = exp (4 π i / r)`.

## Main definitions

* `VolumeConjecture.Expansion.levelDilog L`: the integral of level `L`.

## Main results

* `VolumeConjecture.Expansion.levelDilog_natCast`: at a natural level it is `qdilog`.
* `VolumeConjecture.Expansion.levelDilog_sub`: the difference equation.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Canon.QuantumDilog

namespace VolumeConjecture.Expansion

/-- The weight of Faddeev's integral of real level `L`. -/
def levelWeight (L : ℝ) (s : ℝ) : ℂ := (4 * contour s * sinh (contour s) * sinh (contour s / L))⁻¹

/-- Faddeev's quantum dilogarithm of real level `L`, on the strip `0 < Re t < 1`. -/
def levelDilog (L : ℝ) (t : ℂ) : ℂ := sechIntegral (levelWeight L) t

/-- At a natural level this is the quantum dilogarithm of that level. -/
theorem levelDilog_natCast (N : ℕ) : levelDilog N = qdilog N := by
  funext t
  simp [levelDilog, qdilog, levelWeight, qdilogWeight, sechIntegral]

variable {L : ℝ}

/-- The divided hyperbolic sine is bounded below by the reciprocal of the level. -/
theorem inv_le_norm_sinh_div (hL : 1 ≤ L) (s : ℝ) : L⁻¹ ≤ ‖sinh (contour s / L)‖ := by
  refine le_trans ?_ (abs_sin_im_le_norm_sinh _)
  have e : (contour s / L).im = Real.pi / 2 / L := by simp [contour, Complex.div_ofReal_im]
  have h := Real.mul_le_sin (x := Real.pi / 2 / L) (by positivity)
    (div_le_self (by positivity) hL)
  rw [e]
  refine le_trans (le_of_eq ?_) (h.trans (le_abs_self _))
  field_simp

/-- The divided hyperbolic sine has no zero on the contour. -/
theorem sinh_contour_div_ne_zero (hL : 1 ≤ L) (s : ℝ) : sinh (contour s / L) ≠ 0 :=
  norm_pos_iff.1 ((inv_pos.2 (zero_lt_one.trans_le hL)).trans_le (inv_le_norm_sinh_div hL s))

/-- The weight is continuous and decays like `sech`. -/
theorem levelWeight_props (hL : 1 ≤ L) :
    Continuous (levelWeight L) ∧ ∀ s, ‖levelWeight L s‖ ≤ L / Real.cosh s := by
  refine ⟨Continuous.inv₀ (by unfold contour; fun_prop) fun s => ?_, fun s => ?_⟩
  · rw [sinh_contour]
    simp [contour_ne_zero, cosh_ofReal_ne_zero, sinh_contour_div_ne_zero hL]
  rw [levelWeight, norm_inv, norm_mul, norm_mul, norm_mul, sinh_contour, norm_mul, norm_I,
    one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.cosh_pos s),
    show ‖(4 : ℂ)‖ = 4 by norm_num, ← inv_div (Real.cosh s) L]
  refine inv_anti₀ (div_pos (Real.cosh_pos s) (zero_lt_one.trans_le hL)) ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul (le_mul_of_one_le_left (Real.cosh_pos s).le ?_) (inv_le_norm_sinh_div hL s)
    (by positivity) (by positivity)
  linarith [one_le_norm_contour s]

/-- The quantum dilogarithm of a real level is holomorphic on the strip. -/
theorem differentiableOn_levelDilog (hL : 1 ≤ L) :
    DifferentiableOn ℂ (levelDilog L) {t : ℂ | 0 < t.re ∧ t.re < 1} := fun _ ht =>
  (hasDerivAt_sechIntegral (levelWeight_props hL).1 (levelWeight_props hL).2 ht.1
    ht.2).differentiableAt.differentiableWithinAt

/-- The difference equation of the quantum dilogarithm of a real level. -/
theorem levelDilog_sub (hL : 1 ≤ L) {t : ℂ} (h1 : 1 / (2 * L) < t.re)
    (h2 : t.re < 1 - 1 / (2 * L)) :
    levelDilog L (t - 1 / (2 * L)) - levelDilog L (t + 1 / (2 * L)) =
      log (1 - exp (2 * Real.pi * I * t)) := by
  have hL0 : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 (zero_lt_one.trans_le hL).ne'
  have he : 0 < 1 / (2 * L) := by positivity
  have hc : (1 / (2 * (L : ℂ))).re = 1 / (2 * L) := by
    rw [show (1 / (2 * (L : ℂ))) = ((1 / (2 * L) : ℝ) : ℂ) by push_cast; rfl, ofReal_re]
  obtain ⟨hw, hb⟩ := levelWeight_props hL
  rw [← logIntegral_eq (he.trans h1) (by linarith), levelDilog, levelDilog, sechIntegral,
    sechIntegral, sechIntegral, ← integral_sub
      (integrable_integrand hw hb (by rw [sub_re, hc]; linarith) (by rw [sub_re, hc]; linarith))
      (integrable_integrand hw hb (by rw [add_re, hc]; linarith) (by rw [add_re, hc]; linarith))]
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

end VolumeConjecture.Expansion

end
