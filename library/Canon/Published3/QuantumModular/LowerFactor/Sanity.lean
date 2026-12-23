import Canon.Published3.QuantumModular.LowerFactor
import Canon.QuantumModular.Form
import Mathlib.NumberTheory.Modular

/-!
# Tests for the factor of automorphy from the lower half-plane

* Properties: on the lower half-plane the factor is the principal power, and for weight `1 / 2` its
  square is the inverse of `cz + d`.
* Link: at the real numbers it is the factor in the definition of a quantum modular form.
* Values: for the inversion `z ↦ -1 / z` and the weight `1 / 2` it is `1 / 2` at `4` and `i` at
  `-1`.
-/

noncomputable section

namespace Published3.LowerFactorSanity

open Complex
open scoped Real MatrixGroups ComplexConjugate

/-- Property. On the lower half-plane the factor is the principal power. -/
theorem lowerAutomorphyFactor_of_im_neg (w : ℝ) (γ : SL(2, ℤ)) {z : ℂ} (hz : z.im < 0) :
    lowerAutomorphyFactor w γ z = ((γ 1 0 : ℂ) * z + γ 1 1) ^ (-w : ℂ) := by
  have him : ((γ 1 0 : ℂ) * z + γ 1 1).im = γ 1 0 * z.im := by simp
  rw [lowerAutomorphyFactor]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hu : 0 < ((γ 1 0 : ℂ) * z + γ 1 1).im := by
      rw [him]
      exact mul_pos_of_neg_of_neg (Int.cast_lt_zero.mpr hc) hz
    have h0 : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := fun h => by simp [h] at hu
    have hl : log (-I * ((γ 1 0 : ℂ) * z + γ 1 1)) = log (-I) + log ((γ 1 0 : ℂ) * z + γ 1 1) := by
      rw [log_mul_eq_add_log_iff (neg_ne_zero.mpr I_ne_zero) h0, arg_neg_I]
      have h1 := arg_nonneg_iff.mpr hu.le
      have h2 := arg_le_pi ((γ 1 0 : ℂ) * z + γ 1 1)
      constructor <;> linarith [Real.pi_pos]
    rw [if_neg hc.ne, Int.sign_eq_neg_one_of_neg hc, Int.cast_neg, Int.cast_one, neg_one_mul,
      neg_one_mul, cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h0),
      cpow_def_of_ne_zero h0, hl, log_neg_I, ← exp_add]
    congr 1
    ring
  · rw [if_pos hc, hc, Int.sign_zero, Int.cast_zero]
    simp
  · have hu : ((γ 1 0 : ℂ) * z + γ 1 1).im < 0 := by
      rw [him]
      exact mul_neg_of_pos_of_neg (Int.cast_pos.mpr hc) hz
    have h0 : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0 := fun h => by simp [h] at hu
    have hl : log (I * ((γ 1 0 : ℂ) * z + γ 1 1)) = log I + log ((γ 1 0 : ℂ) * z + γ 1 1) := by
      rw [log_mul_eq_add_log_iff I_ne_zero h0, arg_I]
      have h1 := arg_neg_iff.mpr hu
      have h2 := neg_pi_lt_arg ((γ 1 0 : ℂ) * z + γ 1 1)
      constructor <;> linarith [Real.pi_pos]
    rw [if_neg hc.ne', Int.sign_eq_one_of_pos hc, Int.cast_one, one_mul, one_mul,
      cpow_def_of_ne_zero (mul_ne_zero I_ne_zero h0), cpow_def_of_ne_zero h0, hl, log_I, ← exp_add]
    congr 1
    ring

/-- Property. For the weight `1 / 2` the square of the factor is the inverse of `cz + d`. -/
theorem lowerAutomorphyFactor_half_sq (γ : SL(2, ℤ)) {z : ℂ} (hz : (γ 1 0 : ℂ) * z + γ 1 1 ≠ 0) :
    lowerAutomorphyFactor (1 / 2) γ z ^ 2 = ((γ 1 0 : ℂ) * z + γ 1 1)⁻¹ := by
  have hp (x : ℂ) : (x ^ (-((1 / 2 : ℝ) : ℂ))) ^ 2 = x⁻¹ := by
    rw [← cpow_nat_mul, ← cpow_neg_one]
    norm_num
  rw [lowerAutomorphyFactor, mul_pow, hp, ← exp_nat_mul]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · rw [if_neg hc.ne, Int.sign_eq_neg_one_of_neg hc, show ((2 : ℕ) : ℂ) * (((-1 : ℤ) : ℂ) * π * I *
      ((1 / 2 : ℝ) : ℂ) / 2) = -(π / 2 * I) by push_cast; ring, exp_neg, exp_pi_div_two_mul_I,
      ← mul_inv]
    congr 1
    push_cast
    linear_combination -((γ 1 0 : ℂ) * z + γ 1 1) * I_sq
  · simp [hc]
  · rw [if_neg hc.ne', Int.sign_eq_one_of_pos hc, show ((2 : ℕ) : ℂ) * (((1 : ℤ) : ℂ) * π * I *
      ((1 / 2 : ℝ) : ℂ) / 2) = π / 2 * I by push_cast; ring, exp_pi_div_two_mul_I]
    field_simp
    simp

/-- Link. At a real number that is no pole the factor is the one in the definition of a quantum
modular form. -/
theorem lowerAutomorphyFactor_ofReal (w : ℝ) (γ : SL(2, ℤ)) (x : ℝ)
    (hx : (γ 1 0 : ℝ) * x + γ 1 1 ≠ 0) :
    lowerAutomorphyFactor w γ x = QuantumModular.automorphyFactor w γ x := by
  obtain ⟨u, hu⟩ : ∃ u : ℝ, (γ 1 0 : ℝ) * x + γ 1 1 = u := ⟨_, rfl⟩
  have hu' : (γ 1 0 : ℂ) * x + γ 1 1 = u := by rw [← hu]; push_cast; rfl
  have h : QuantumModular.automorphyFactor w γ x =
      if 0 < γ 1 0 then conj ((u : ℂ) ^ (-(w : ℂ))) else (u : ℂ) ^ (-(w : ℂ)) := by
    rw [← hu]
    rfl
  have hneg (hn : u < 0) : log (u : ℂ) = Real.log (-u) + π * I := by
    rw [← log_neg_one, ← log_ofReal_mul (neg_pos.mpr hn) (neg_ne_zero.mpr one_ne_zero)]
    simp
  have hI (σ : ℂ) (hσ : σ ≠ 0) (hn : u < 0) : log (σ * u) = Real.log (-u) + log (-σ) := by
    rw [← log_ofReal_mul (neg_pos.mpr hn) (neg_ne_zero.mpr hσ)]
    congr 1
    push_cast
    ring
  have hI' (σ : ℂ) (hσ : σ ≠ 0) (hp : 0 < u) : log (σ * u) = log (u : ℂ) + log σ := by
    rw [mul_comm, log_ofReal_mul hp hσ, ofReal_log hp.le]
  rw [hu] at hx
  have h0 : (u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx
  rw [h, lowerAutomorphyFactor, hu']
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · rw [if_neg hc.ne, if_neg hc.not_gt, Int.sign_eq_neg_one_of_neg hc, Int.cast_neg, Int.cast_one,
      neg_one_mul, neg_one_mul, cpow_def_of_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h0),
      cpow_def_of_ne_zero h0, ← exp_add]
    congr 1
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [hI _ (neg_ne_zero.mpr I_ne_zero) hn, hneg hn, neg_neg, log_I]
      ring
    · rw [hI' _ (neg_ne_zero.mpr I_ne_zero) hp, log_neg_I]
      ring
  · rw [if_pos hc, if_neg hc.not_gt, hc, Int.sign_zero, ← hu', hc]
    simp
  · rw [if_neg hc.ne', if_pos hc, Int.sign_eq_one_of_pos hc, Int.cast_one, one_mul, one_mul,
      cpow_def_of_ne_zero (mul_ne_zero I_ne_zero h0), cpow_def_of_ne_zero h0, ← exp_add, ← exp_conj]
    congr 1
    rcases lt_or_gt_of_ne hx with hn | hp
    · rw [hI _ I_ne_zero hn, hneg hn, log_neg_I]
      simp only [map_mul, map_add, map_neg, conj_ofReal, conj_I]
      ring
    · rw [hI' _ I_ne_zero hp, log_I, ← ofReal_log hp.le]
      simp only [map_mul, map_neg, conj_ofReal]
      ring

/-- Value. For the inversion and the weight `1 / 2` the factor at `4` is the positive number
`4 ^ (-1 / 2)`. -/
theorem lowerAutomorphyFactor_S_four : lowerAutomorphyFactor (1 / 2) ModularGroup.S 4 = 1 / 2 := by
  have h : lowerAutomorphyFactor (1 / 2) ModularGroup.S 4 =
      exp (1 / 2 * (π / 2 * I)) * (((4 : ℝ) : ℂ) * I) ^ (-((1 / 2 : ℝ) : ℂ)) := by
    rw [lowerAutomorphyFactor]
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val]
    norm_num
    ring_nf
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
  rw [h, cpow_def_of_ne_zero (mul_ne_zero (by norm_num) I_ne_zero),
    log_ofReal_mul four_pos I_ne_zero, log_I, ← exp_add, h4, show (1 / 2 : ℂ) * (π / 2 * I) +
      (((2 * Real.log 2 : ℝ) : ℂ) + π / 2 * I) * -((1 / 2 : ℝ) : ℂ) = -(Real.log 2 : ℝ) by
        push_cast; ring, ← ofReal_neg, ← ofReal_exp, Real.exp_neg, Real.exp_log two_pos]
  norm_num

/-- Value. For the inversion and the weight `1 / 2` the factor at `-1` is `i`, the limit of the
principal `z ^ (-1 / 2)` from below, and not its limit `-i` from above. -/
theorem lowerAutomorphyFactor_S_neg_one :
    lowerAutomorphyFactor (1 / 2) ModularGroup.S (-1) = I := by
  have h : lowerAutomorphyFactor (1 / 2) ModularGroup.S (-1) =
      exp (1 / 2 * (π / 2 * I)) * (-I) ^ (-((1 / 2 : ℝ) : ℂ)) := by
    rw [lowerAutomorphyFactor]
    simp only [ModularGroup.S, Matrix.SpecialLinearGroup.coe_mk, Matrix.of_apply, Matrix.cons_val]
    norm_num
    ring_nf
  rw [h, cpow_def_of_ne_zero (neg_ne_zero.mpr I_ne_zero), log_neg_I, ← exp_add,
    show (1 / 2 : ℂ) * (π / 2 * I) + -(π / 2) * I * -((1 / 2 : ℝ) : ℂ) = π / 2 * I by
      push_cast; ring, exp_pi_div_two_mul_I]

end Published3.LowerFactorSanity

end
