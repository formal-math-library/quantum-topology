import Canon.Other.Proofs.Lemmas.Topology.LoopWinding

/-!
# Winding of round circles

A circle run once anticlockwise winds once around the points inside it and not around those
outside.
-/

noncomputable section

open Complex
open scoped Real

namespace Canon

lemma norm_exp_mul_two_pi_I (t : ℝ) : ‖exp (t * (2 * π * I))‖ = 1 := by
  rw [show (t : ℂ) * (2 * π * I) = ((t * (2 * π) : ℝ) : ℂ) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

lemma periodic_exp_mul_two_pi_I : Function.Periodic (fun t : ℝ => exp (t * (2 * π * I))) 1 :=
  fun t => by
    simp only [ofReal_add, ofReal_one, add_mul, one_mul, exp_add, exp_two_pi_mul_I, mul_one]

lemma hasLogShift_circle_of_norm_lt {c : ℂ} {r : ℝ} (h : ‖c‖ < r) :
    HasLogShift (fun t => c + r * exp (t * (2 * π * I))) 1 := by
  have hr : (0 : ℝ) < r := (norm_nonneg c).trans_lt h
  have hb := (hasLogShift_exp (Real.log r) 1).mul_slitPlane
    (g := fun t => 1 + c / (r * exp (t * (2 * π * I))))
    (continuous_const.add (continuous_const.div (by fun_prop) fun t =>
      mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)))
    (fun t => by simp only [periodic_exp_mul_two_pi_I t])
    (fun t => Complex.mem_slitPlane_of_norm_lt_one (by
      rw [norm_div, norm_mul, norm_exp_mul_two_pi_I, mul_one, norm_real,
        Real.norm_of_nonneg hr.le, div_lt_one hr]
      exact h))
  convert hb using 2 with t
  rw [exp_add, ← ofReal_exp, Real.exp_log hr, Int.cast_one, one_mul]
  have hne : (r : ℂ) * exp (t * (2 * π * I)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr.ne') (exp_ne_zero _)
  rw [add_mul, one_mul, div_mul_cancel₀ _ hne, add_comm]

lemma hasLogShift_circle_of_lt_norm {c : ℂ} {r : ℝ} (hr : 0 ≤ r) (h : r < ‖c‖) :
    HasLogShift (fun t => c + r * exp (t * (2 * π * I))) 0 := by
  have hc : c ≠ 0 := norm_pos_iff.1 (hr.trans_lt h)
  have hb := (hasLogShift_of_mem_slitPlane (f := fun t => 1 + r * exp (t * (2 * π * I)) / c)
    (by fun_prop) (fun t => by simp only [periodic_exp_mul_two_pi_I t])
    (fun t => Complex.mem_slitPlane_of_norm_lt_one (by
      rw [norm_div, norm_mul, norm_exp_mul_two_pi_I, mul_one, norm_real,
        Real.norm_of_nonneg hr, div_lt_one (norm_pos_iff.2 hc)]
      exact h))).const_mul hc
  convert hb using 2 with t
  rw [mul_add, mul_one, mul_div_cancel₀ _ hc]

/-- The complex difference of a point of the plane and a point of the horizontal axis. -/
def axisOffset (p : ℝ) (q : ℝ × ℝ) : ℂ := ⟨q.1 - p, q.2⟩

lemma axisOffset_circle (p c r t : ℝ) :
    axisOffset p (c + r * Real.cos (2 * π * t), r * Real.sin (2 * π * t)) =
      ((c - p : ℝ) : ℂ) + r * exp (t * (2 * π * I)) := by
  rw [show (t : ℂ) * (2 * π * I) = ((2 * π * t : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext <;> simp [axisOffset, exp_re, exp_im]; ring

lemma hasLogShift_axisOffset_of_abs_lt {p c r : ℝ} (h : |c - p| < r) :
    HasLogShift
      (fun t => axisOffset p (c + r * Real.cos (2 * π * t), r * Real.sin (2 * π * t))) 1 := by
  simp only [axisOffset_circle]
  exact hasLogShift_circle_of_norm_lt (by rwa [norm_real, Real.norm_eq_abs])

lemma hasLogShift_axisOffset_of_lt_abs {p c r : ℝ} (hr : 0 ≤ r) (h : r < |c - p|) :
    HasLogShift
      (fun t => axisOffset p (c + r * Real.cos (2 * π * t), r * Real.sin (2 * π * t))) 0 := by
  simp only [axisOffset_circle]
  exact hasLogShift_circle_of_lt_norm hr (by rwa [norm_real, Real.norm_eq_abs])

end Canon

end
