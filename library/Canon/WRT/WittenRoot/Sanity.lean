/-
Tests for the Kauffman bracket variable of the quantum `SU(2)` invariant of level `r`.
-/
import Canon.WRT.WittenRoot
import Canon.Lemmas.WRT.WittenValue

/-!
# Tests for the root of unity of the quantum `SU(2)` invariant

The Kauffman bracket variable `A` of the level `r` is a primitive `4r`-th root of unity, its
fourth power is `q = exp(2πi/r)` and its opposite is the fourth root `exp(πi/(2r))` of `q`.  For
`r = 1` it is `-i`; for `r = 2` its square is `i`; for `r = 3` its cube is `-i`, which
distinguishes it from `exp(πi/6)`, whose cube is `i`.
-/

namespace WRT

open scoped Real
open Complex

/-- The Kauffman bracket variable `A` of the level `r ≥ 1` is a primitive `4r`-th root of unity,
its fourth power is `q = exp(2πi/r)` and its opposite is the fourth root `exp(πi/(2r))` of `q`. -/
theorem isPrimitiveRoot_coe_wittenRoot (r : ℕ) (hr : 1 ≤ r) :
    IsPrimitiveRoot (wittenRoot r : ℂ) (4 * r) ∧ (wittenRoot r : ℂ) ^ 4 = cexp (2 * π * I / r) ∧
      -(wittenRoot r : ℂ) = cexp (π * I / (2 * r)) := by
  refine ⟨isPrimitiveRoot_neg_exp hr, ?_, by simp [wittenRoot]⟩
  have h : (wittenRoot r : ℂ) ^ 2 = cexp (π * I / r) := neg_exp_sq r
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, sq, ← Complex.exp_add]
  congr 1
  ring

/-- For `r = 1` the variable is `-i`. -/
theorem coe_wittenRoot_one : (wittenRoot 1 : ℂ) = -I := by
  have h : (wittenRoot 1 : ℂ) = -cexp (π * I / (2 * ((1 : ℕ) : ℂ))) := rfl
  rw [h, show π * I / (2 * ((1 : ℕ) : ℂ)) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- For `r = 2` the square of the variable is `i`. -/
theorem coe_wittenRoot_two_sq : (wittenRoot 2 : ℂ) ^ 2 = I := by
  have h : (wittenRoot 2 : ℂ) ^ 2 = cexp (π * I / ((2 : ℕ) : ℂ)) := neg_exp_sq 2
  rw [h, show π * I / ((2 : ℕ) : ℂ) = ((π / 2 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two,
    Real.sin_pi_div_two]
  simp

/-- For `r = 3` the cube of the variable is `-i`, and not `i`, the cube of `exp(πi/6)`. -/
theorem coe_wittenRoot_three_pow_three :
    (wittenRoot 3 : ℂ) ^ 3 = -I ∧ cexp (π * I / (2 * (3 : ℕ))) ^ 3 ≠ (wittenRoot 3 : ℂ) ^ 3 := by
  have h : (wittenRoot 3 : ℂ) ^ 3 = -I := neg_exp_pi_div_six_pow_three
  refine ⟨h, ?_⟩
  rw [h, exp_pi_div_six_pow_three]
  intro h2
  have h3 := congrArg Complex.im h2
  norm_num at h3

end WRT
