import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.DilogEndpoint

/-!
# An explicit first-order bound for Faddeev's dilogarithm of real level

For a level `L ≥ 1` and `0 < Re t < 1` Faddeev's integral differs from `L` times the classical
dilogarithm by at most `π exp (-π Im t) / (8 L sin (π Re t))`.  All constants are explicit, as
effective estimates need.

## Main results

* `VolumeConjecture.Expansion.norm_sinhFactor_sub_one_le`: `|w / sinh w - 1| ≤ |w|² / 2` on the
  strip `|Im w| ≤ π / 2`.
* `VolumeConjecture.Expansion.norm_levelDilog_sub_mul_dilog_le`: the bound above.
-/

noncomputable section

open Complex MeasureTheory Filter Canon.QuantumDilog

namespace VolumeConjecture.Expansion

/-- Near the origin the hyperbolic sine is the identity up to a cubic term. -/
theorem norm_sinh_sub_self_le {w : ℂ} (hw : ‖w‖ ≤ 3) :
    ‖sinh w - w‖ ≤ ‖w‖ ^ 3 / 6 + ‖w‖ ^ 5 / 60 := by
  have h : ∀ z : ℂ, ‖z‖ = ‖w‖ →
      ‖exp z - ∑ m ∈ Finset.range 5, z ^ m / (m.factorial : ℂ)‖ ≤ ‖w‖ ^ 5 / 120 * 2 := fun z hz => by
    have := Complex.exp_bound' (x := z) (n := 5)
      (by rw [hz]; norm_num; linarith)
    rw [hz] at this
    simpa [Nat.factorial] using this
  have e : sinh w - w = w ^ 3 / 6 +
      ((exp w - ∑ m ∈ Finset.range 5, w ^ m / (m.factorial : ℂ)) -
        (exp (-w) - ∑ m ∈ Finset.range 5, (-w) ^ m / (m.factorial : ℂ))) / 2 := by
    rw [sinh.eq_def]
    simp [Finset.sum_range_succ, Nat.factorial]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (h w rfl) (h (-w) (norm_neg w)))) zero_le_two).trans (le_of_eq ?_)
  ring

/-- **An explicit bound for `w / sinh w`** on the strip `|Im w| ≤ π / 2`. -/
theorem norm_sinhFactor_sub_one_le {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    ‖sinhFactor w - 1‖ ≤ ‖w‖ ^ 2 / 2 := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [sinhFactor_zero]
  have hp := Real.pi_lt_d2
  rcases le_or_gt (‖w‖ ^ 2) (26 / 5 : ℝ) with h | h
  · have hs := le_norm_sinh hw
    have hpos : 0 < ‖sinh w‖ :=
      (mul_pos (by positivity) (norm_pos_iff.2 h0)).trans_le hs
    have h3 : ‖w‖ ≤ 3 := by nlinarith [norm_nonneg w]
    rw [sinhFactor_of_ne h0, div_sub_one (norm_pos_iff.1 hpos), norm_div, norm_sub_rev,
      div_le_iff₀ hpos]
    refine (norm_sinh_sub_self_le h3).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left hs (by positivity)))
    have hc : (31 / 100 : ℝ) ≤ 1 / Real.pi := by
      rw [le_div_iff₀ Real.pi_pos]
      linarith
    calc ‖w‖ ^ 3 / 6 + ‖w‖ ^ 5 / 60 = ‖w‖ ^ 3 * (1 / 6 + ‖w‖ ^ 2 / 60) := by ring
      _ ≤ ‖w‖ ^ 3 * (1 / Real.pi) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith [norm_sinhFactor_le hw]

/-- A bound `K |w|²` of `w / sinh w - 1` on the contour of level `L` bounds the first-order
remainder by `K π exp (-π Im t) / (4 L sin (π Re t))`. -/
theorem norm_levelDilog_sub_mul_dilog_le_of_bound {L K : ℝ} (hL : 1 ≤ L)
    (hK : ∀ w : ℂ, |w.im| ≤ Real.pi / 2 / L → ‖sinhFactor w - 1‖ ≤ K * ‖w‖ ^ 2) {t : ℂ}
    (ht : 0 < t.re) (ht' : t.re < 1) :
    ‖levelDilog L t - L * dilog t‖ ≤
      K * Real.pi * Real.exp (-(Real.pi * t.im)) / (4 * L * Real.sin (Real.pi * t.re)) := by
  have hL' : (0 : ℝ) < L := zero_lt_one.trans_le hL
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL'.ne'
  set a : ℝ := 2 * t.re - 1
  have hker := integral_exp_mul_div_cosh (a := (a : ℂ))
    (by rw [ofReal_re, abs_lt]; constructor <;> simp only [a] <;> linarith)
  have hcos : Real.cos (Real.pi * a / 2) = Real.sin (Real.pi * t.re) := by
    rw [← Real.cos_sub_pi_div_two]
    congr 1
    simp only [a]
    ring
  have hval : ∫ s : ℝ, Real.exp (a * s) / Real.cosh s = Real.pi / Real.sin (Real.pi * t.re) := by
    apply ofReal_injective
    rw [← integral_complex_ofReal, ← hcos]
    simpa using hker
  have hsin : 0 < Real.sin (Real.pi * t.re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht) (by nlinarith [Real.pi_pos])
  have hint : Integrable fun s : ℝ => Real.exp (a * s) / Real.cosh s := by
    by_contra h
    rw [integral_undef h] at hval
    exact (div_pos Real.pi_pos hsin).ne hval
  obtain ⟨hw, hb⟩ := levelWeight_props hL
  rw [levelDilog, dilog, sechIntegral, sechIntegral, ← integral_const_mul,
    ← integral_sub (integrable_integrand hw hb ht ht')
      ((integrable_integrand dilogWeight_props.1 dilogWeight_props.2 ht ht').const_mul _)]
  refine (norm_integral_le_of_norm_le
    (hint.const_mul (K * Real.exp (-(Real.pi * t.im)) / (4 * L))) (Eventually.of_forall fun s => ?_)).trans
      (le_of_eq ?_)
  · have hc := contour_ne_zero s
    have hs : sinh (contour s / L) ≠ 0 := sinh_contour_div_ne_zero hL s
    have him : |(contour s / L).im| ≤ Real.pi / 2 / L := by
      rw [Complex.div_ofReal_im, abs_div, abs_of_pos hL']
      simp [contour, abs_of_pos (half_pos Real.pi_pos)]
    have e : exp ((2 * t - 1) * contour s) * levelWeight L s -
        (L : ℂ) * (exp ((2 * t - 1) * contour s) * dilogWeight s) =
        (L : ℂ) * (exp ((2 * t - 1) * contour s) * dilogWeight s) *
          (sinhFactor (contour s / L) - 1) := by
      rw [sinhFactor_of_ne (div_ne_zero hc hLC), levelWeight, dilogWeight]
      field_simp
    have hpos : 0 < ‖contour s‖ := norm_pos_iff.2 hc
    rw [e, norm_mul, norm_mul, norm_mul, norm_exp_contour, dilogWeight, norm_inv, norm_mul,
      norm_mul, norm_pow, sinh_contour, norm_mul, norm_I, one_mul, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hL', abs_of_pos (Real.cosh_pos s),
      show ‖(4 : ℂ)‖ = 4 by norm_num, sub_eq_add_neg, Real.exp_add]
    refine (mul_le_mul_of_nonneg_left (hK _ him) (by positivity)).trans
      (le_of_eq ?_)
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hL']
    have := Real.cosh_pos s
    simp only [a]
    field_simp
  · rw [integral_const_mul, hval]
    field_simp

/-- **An explicit first-order bound.** Faddeev's integral of level `L ≥ 1` is `L` times the
dilogarithm up to `π exp (-π Im t) / (8 L sin (π Re t))`. -/
theorem norm_levelDilog_sub_mul_dilog_le {L : ℝ} (hL : 1 ≤ L) {t : ℂ} (ht : 0 < t.re)
    (ht' : t.re < 1) :
    ‖levelDilog L t - L * dilog t‖ ≤
      Real.pi * Real.exp (-(Real.pi * t.im)) / (8 * L * Real.sin (Real.pi * t.re)) := by
  refine (norm_levelDilog_sub_mul_dilog_le_of_bound (K := 1 / 2) hL (fun w hw =>
    (norm_sinhFactor_sub_one_le (hw.trans (div_le_self (by positivity) hL))).trans_eq (by ring))
    ht ht').trans_eq ?_
  rw [show 8 * L * Real.sin (Real.pi * t.re) = 2 * (4 * L * Real.sin (Real.pi * t.re)) by ring,
    div_mul_eq_div_div]
  ring

end VolumeConjecture.Expansion

end
