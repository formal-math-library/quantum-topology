/-
Tests for the quantum factorial as a product of sines.
-/
import Canon.Published3.QuantumGroup.SineFactorial
import Canon.QuantumGroup.CurlyFactorial.Sanity

/-!
# Tests for the quantum factorial as a product of sines

* The recursion `{n + 1}! = {n}! {n + 1}` with `{0}! = 1`, and the values at the level `3`.
* The relation to the complex quantum factorial, whose factors are `q ^ j - q ^ (-j)`: it is
  `i ^ n {n}!`.
* At an odd level `r` the factorials `{0}!, …, {r - 1}!` do not vanish, the last of them is `r` up
  to its sign, and all later ones are `0`.
-/

namespace Published3

open Complex

/-- The empty product: `{0}! = 1`. -/
theorem sineFactorial_zero_right (r : ℕ) : sineFactorial r 0 = 1 := by
  simp [sineFactorial]

/-- The recursion `{n + 1}! = {n}! {n + 1}` with `{n + 1} = 2 sin (2π(n + 1)/r)`. -/
theorem sineFactorial_succ (r n : ℕ) : sineFactorial r (n + 1) =
    sineFactorial r n * (2 * Real.sin (2 * Real.pi * (n + 1) / r)) := by
  unfold sineFactorial
  rw [Finset.prod_Icc_succ_top (by omega)]
  push_cast
  ring

/-- The complex quantum factorial with the factors `q ^ j - q ^ (-j)` at `q = e^{2πi/r}` is
`i ^ n` times the product of sines. -/
theorem curlyFactorial_eq_I_pow_mul_sineFactorial (r n : ℕ) :
    QuantumGroup.curlyFactorial r n = I ^ n * (sineFactorial r n : ℂ) := by
  induction n with
  | zero => simp [QuantumGroup.curlyFactorial_zero_right, sineFactorial_zero_right]
  | succ n ih =>
    rw [QuantumGroup.curlyFactorial_succ_eq, QuantumGroup.exp_pow_sub_inv_eq_two_I_mul_sin, ih,
      sineFactorial_succ]
    push_cast
    ring

/-- At the level `3`, `{1}! = √3`. -/
theorem sineFactorial_three_one : sineFactorial 3 1 = Real.sqrt 3 := by
  have h := curlyFactorial_eq_I_pow_mul_sineFactorial 3 1
  rw [QuantumGroup.curlyFactorial_three_one, pow_one] at h
  exact_mod_cast (mul_left_cancel₀ I_ne_zero h).symm

/-- At the level `3`, `{2}! = -3`: the second factor is negative. -/
theorem sineFactorial_three_two : sineFactorial 3 2 = -3 := by
  have h := curlyFactorial_eq_I_pow_mul_sineFactorial 3 2
  rw [QuantumGroup.curlyFactorial_three_two, I_sq] at h
  have h' : (sineFactorial 3 2 : ℂ) = ((-3 : ℝ) : ℂ) := by
    push_cast
    linear_combination h
  exact_mod_cast h'

/-- At an odd level `r` the factorials `{0}!, …, {r - 1}!` do not vanish, and all others do. -/
theorem sineFactorial_eq_zero_iff {r : ℕ} (hr : Odd r) (n : ℕ) :
    sineFactorial r n = 0 ↔ r ≤ n := by
  rw [← QuantumGroup.curlyFactorial_eq_zero_iff_of_odd hr,
    curlyFactorial_eq_I_pow_mul_sineFactorial]
  simp [I_ne_zero]

/-- At an odd level `r` the last factorial that does not vanish is `r` up to its sign. -/
theorem abs_sineFactorial_pred {r : ℕ} (hr : Odd r) : |sineFactorial r (r - 1)| = r := by
  have h := congrArg norm (curlyFactorial_eq_I_pow_mul_sineFactorial r (r - 1))
  rw [QuantumGroup.curlyFactorial_pred_of_odd hr, norm_mul, norm_pow, norm_I, one_pow, one_mul,
    norm_real, Real.norm_eq_abs, norm_natCast] at h
  exact h.symm

end Published3
