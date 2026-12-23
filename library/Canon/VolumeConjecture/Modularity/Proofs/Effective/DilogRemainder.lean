import Canon.VolumeConjecture.Modularity.Proofs.LevelDilogBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# The first-order remainder of Faddeev's dilogarithm at a large level

For `|Im w| ≤ 1/20` the factor `w / sinh w` differs from `1` by at most `|w|² / 5`, close to its
quadratic term `|w|² / 6`.  So at a level `L ≥ 32` Faddeev's dilogarithm differs from `L` times
the dilogarithm by at most `π exp (-π Im t) / (20 L sin (π Re t))`.

## Main results

* `VolumeConjecture.Expansion.norm_sinhFactor_sub_one_le_of_im_le`
* `VolumeConjecture.Expansion.norm_qdilog_sub_mul_dilog_le`: the bound at a natural level.
-/

noncomputable section

open Complex Canon.QuantumDilog

namespace VolumeConjecture.Expansion

/-- A lower bound of `sinh` squared. -/
theorem sq_add_pow_four_div_le_sinh_sq (x : ℝ) : x ^ 2 + x ^ 4 / 3 ≤ Real.sinh x ^ 2 := by
  have h := (Real.hasSum_cosh (2 * x)).summable.sum_le_tsum (Finset.range 3)
    fun n _ => by rw [pow_mul]; positivity
  rw [(Real.hasSum_cosh (2 * x)).tsum_eq, Real.cosh_two_mul] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  nlinarith [Real.cosh_sq x]

/-- **`w / sinh w` near the real axis.** -/
theorem norm_sinhFactor_sub_one_le_of_im_le {w : ℂ} (hw : |w.im| ≤ 1 / 20) :
    ‖sinhFactor w - 1‖ ≤ ‖w‖ ^ 2 / 5 := by
  rcases eq_or_ne w 0 with rfl | h0
  · simp [sinhFactor_zero]
  have hy : w.im ^ 2 ≤ 1 / 400 := by nlinarith [abs_nonneg w.im, sq_abs w.im]
  have hsin : (999 / 1000) * w.im ^ 2 ≤ Real.sin w.im ^ 2 := by
    have h1 : |w.im| * (1999 / 2000) ≤ |Real.sin w.im| := by
      rcases (abs_nonneg w.im).eq_or_lt with he | hpos
      · simp [← he]
      have := Real.sin_gt_sub_cube hpos
      rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [Real.pi_gt_three])]
      nlinarith [sq_abs w.im]
    nlinarith [mul_self_le_mul_self (by positivity) h1, sq_abs w.im, sq_abs (Real.sin w.im)]
  have hnsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; ring
  have hsinh : ‖sinh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
    conv_lhs => rw [← re_add_im w]
    rw [sinh_add, sinh_mul_I, cosh_mul_I, Complex.sq_norm, normSq_apply]
    simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    linear_combination (Real.sin w.im ^ 2) * Real.cosh_sq w.re +
      (Real.sinh w.re ^ 2) * Real.sin_sq_add_cos_sq w.im
  have hlow := sq_add_pow_four_div_le_sinh_sq w.re
  have hpos : 0 < ‖sinh w‖ :=
    (mul_pos (by positivity) (norm_pos_iff.2 h0)).trans_le
      (le_norm_sinh (hw.trans (by linarith [Real.pi_gt_three])))
  have hN := norm_pos_iff.2 h0
  set r := ‖w‖ with hr
  rcases le_or_gt r 3 with h3 | h3
  · rw [sinhFactor_of_ne h0, div_sub_one (norm_pos_iff.1 hpos), norm_div, norm_sub_rev,
      div_le_iff₀ hpos]
    refine (norm_sinh_sub_self_le h3).trans ?_
    have key : (r * (5 / 6 + r ^ 2 / 12)) ^ 2 ≤ ‖sinh w‖ ^ 2 := by
      rw [hsinh]
      have h9 : r ^ 2 ≤ 9 := by nlinarith
      have hr4 : r ^ 4 = (w.re ^ 2 + w.im ^ 2) ^ 2 := by rw [← hnsq]; ring
      have hx : w.re ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg w.im]
      nlinarith [mul_le_mul_of_nonneg_left hy (sq_nonneg r),
        mul_nonneg (sq_nonneg r) (sub_nonneg.2 h9), sq_nonneg (r ^ 2 - 2), sq_nonneg w.re,
        mul_nonneg (mul_nonneg (sq_nonneg r) (sq_nonneg r)) (sub_nonneg.2 h9)]
    have hle := le_of_pow_le_pow_left₀ two_ne_zero hpos.le key
    calc r ^ 3 / 6 + r ^ 5 / 60 = r ^ 2 / 5 * (r * (5 / 6 + r ^ 2 / 12)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (by positivity)
  · refine (norm_sub_le _ _).trans ?_
    rw [norm_one, sinhFactor_of_ne h0, norm_div]
    have key : r / ‖sinh w‖ ≤ 4 / 5 := by
      rw [div_le_iff₀ hpos]
      have : (r * (5 / 4)) ^ 2 ≤ ‖sinh w‖ ^ 2 := by
        rw [hsinh]; nlinarith [mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 3) h3]
      nlinarith [le_of_pow_le_pow_left₀ two_ne_zero hpos.le this]
    nlinarith

/-- **The first-order remainder at a level `N ≥ 32`.** -/
theorem norm_qdilog_sub_mul_dilog_le {N : ℕ} (hN : 32 ≤ N) {t : ℂ} (ht : 0 < t.re)
    (ht' : t.re < 1) :
    ‖qdilog N t - N * dilog t‖ ≤
      Real.pi * Real.exp (-(Real.pi * t.im)) / (20 * N * Real.sin (Real.pi * t.re)) := by
  have hN' : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have h := norm_levelDilog_sub_mul_dilog_le_of_bound (L := (N : ℝ)) (K := 1 / 5) (by linarith)
    (fun w hw => (norm_sinhFactor_sub_one_le_of_im_le (hw.trans ?_)).trans_eq (by ring)) ht ht'
  · rw [levelDilog_natCast, ofReal_natCast] at h
    refine h.trans_eq ?_
    rw [show 20 * (N : ℝ) * Real.sin (Real.pi * t.re) =
      5 * (4 * N * Real.sin (Real.pi * t.re)) by ring, div_mul_eq_div_div]
    ring
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.pi_lt_d2]

end VolumeConjecture.Expansion

end
