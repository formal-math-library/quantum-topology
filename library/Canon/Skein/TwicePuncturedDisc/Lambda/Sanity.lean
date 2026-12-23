/-
Tests for the numbers `λ_k`.
-/
import Canon.Skein.TwicePuncturedDisc.Lambda
import Canon.Lemmas.Skein.Chebyshev
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for the numbers `λ_k`

The tests give the values `λ_(-1) = -2` and `λ_0 = -(ξ² + ξ⁻²)`, the symmetry
`λ_(-k-2) = λ_k`, the three-term recursion `λ_(k+1) + λ_(k-1) = (ξ² + ξ⁻²) λ_k` and its closed
form `λ_(n-1) = -T_n (ξ² + ξ⁻²)` with the Chebyshev polynomial `T_n`, and the period `2 N` in `k`
when `ξ ^ 4` is an `N`-th root of unity.  They compute all `λ_k` for `ξ = 1` and `ξ = i`, and the
first ones when `ξ ^ 4 = -1`, as at the eighth root of unity `ξ = exp (πi/4)`, and decide when
two of the numbers are equal.
-/

namespace Skein.TwicePuncturedDisc.LambdaSanity

open Polynomial

/-! ### First values and symmetry -/

/-- `λ_(-1) = -2`, for every `ξ`. -/
theorem lambda_neg_one (ξ : ℂ) : lambda ξ (-1) = -2 := by
  unfold lambda
  norm_num

/-- `λ_0 = -(ξ² + ξ⁻²)`, the value of a trivial framed knot in the skein module at `ξ`. -/
theorem lambda_zero (ξ : ℂ) : lambda ξ 0 = -(ξ ^ 2 + (ξ ^ 2)⁻¹) := by
  unfold lambda
  have h1 : (2 * 0 + 2 : ℤ) = (2 : ℕ) := by norm_num
  have h2 : (-2 * 0 - 2 : ℤ) = -((2 : ℕ) : ℤ) := by norm_num
  rw [h1, h2, zpow_neg, zpow_natCast]

/-- The symmetry `λ_(-k-2) = λ_k`. -/
theorem lambda_neg_sub_two (ξ : ℂ) (k : ℤ) : lambda ξ (-k - 2) = lambda ξ k := by
  unfold lambda
  have h1 : 2 * (-k - 2) + 2 = -2 * k - 2 := by ring
  have h2 : -2 * (-k - 2) - 2 = 2 * k + 2 := by ring
  rw [h1, h2, add_comm]

/-! ### The recursion and the Chebyshev polynomials -/

/-- The three-term recursion `λ_(k+1) + λ_(k-1) = (ξ² + ξ⁻²) λ_k`. -/
theorem lambda_add_one_add_lambda_sub_one {ξ : ℂ} (hξ : ξ ≠ 0) (k : ℤ) :
    lambda ξ (k + 1) + lambda ξ (k - 1) = (ξ ^ 2 + (ξ ^ 2)⁻¹) * lambda ξ k := by
  unfold lambda
  have e1 : ξ ^ (2 * (k + 1) + 2) = ξ ^ (2 * k + 2) * ξ ^ 2 := by
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + (2 : ℕ) by push_cast; ring, zpow_add₀ hξ,
      zpow_natCast]
  have e2 : ξ ^ (-2 * (k + 1) - 2) = ξ ^ (-2 * k - 2) * (ξ ^ 2)⁻¹ := by
    rw [show -2 * (k + 1) - 2 = -2 * k - 2 + -((2 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ hξ,
      zpow_neg, zpow_natCast]
  have e3 : ξ ^ (2 * (k - 1) + 2) = ξ ^ (2 * k + 2) * (ξ ^ 2)⁻¹ := by
    rw [show 2 * (k - 1) + 2 = 2 * k + 2 + -((2 : ℕ) : ℤ) by push_cast; ring, zpow_add₀ hξ,
      zpow_neg, zpow_natCast]
  have e4 : ξ ^ (-2 * (k - 1) - 2) = ξ ^ (-2 * k - 2) * ξ ^ 2 := by
    rw [show -2 * (k - 1) - 2 = -2 * k - 2 + (2 : ℕ) by push_cast; ring, zpow_add₀ hξ,
      zpow_natCast]
  rw [e1, e2, e3, e4]
  ring

/-- The closed form of the recursion: `λ_(n-1) = -T_n (ξ² + ξ⁻²)`, where `T_n` is the Chebyshev
polynomial with `T_0 = 2`, `T_1 = x` and `T_n = x T_(n-1) - T_(n-2)`. -/
theorem lambda_natCast_sub_one {ξ : ℂ} (hξ : ξ ≠ 0) (n : ℕ) :
    lambda ξ (n - 1) = -(Chebyshev.C ℂ n).eval (ξ ^ 2 + (ξ ^ 2)⁻¹) := by
  have hab : ξ ^ 2 * (ξ ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hξ)
  rw [Chebyshev.eval_C_add_of_mul_eq_one hab n]
  unfold lambda
  have h1 : (2 * ((n : ℤ) - 1) + 2 : ℤ) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
  have h2 : (-2 * ((n : ℤ) - 1) - 2 : ℤ) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
  rw [h1, h2, zpow_neg, zpow_natCast, pow_mul, inv_pow]

/-! ### Roots of unity -/

/-- If `ξ ^ (4 N) = 1`, the numbers `λ_k` have the period `2 N` in `k`. -/
theorem lambda_add_of_pow_eq_one {ξ : ℂ} {N : ℕ} (h : ξ ^ (4 * N) = 1) (k : ℤ) :
    lambda ξ (k + 2 * N) = lambda ξ k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, mul_zero, add_zero]
  have hξ : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow (by omega)] at h
    exact zero_ne_one h
  unfold lambda
  have e1 : ξ ^ (2 * (k + 2 * (N : ℤ)) + 2) = ξ ^ (2 * k + 2) := by
    rw [show 2 * (k + 2 * (N : ℤ)) + 2 = 2 * k + 2 + ((4 * N : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ hξ, zpow_natCast, h, mul_one]
  have e2 : ξ ^ (-2 * (k + 2 * (N : ℤ)) - 2) = ξ ^ (-2 * k - 2) := by
    rw [show -2 * (k + 2 * (N : ℤ)) - 2 = -2 * k - 2 + -((4 * N : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ hξ, zpow_neg, zpow_natCast, h, inv_one, mul_one]
  rw [e1, e2]

/-- In the setting of the source, where `ξ ^ 4` is a primitive `N`-th root of unity, the numbers
`λ_k` have the period `2 N` in `k`. -/
theorem lambda_add_of_isPrimitiveRoot {ξ : ℂ} {N : ℕ} (h : IsPrimitiveRoot (ξ ^ 4) N) (k : ℤ) :
    lambda ξ (k + 2 * N) = lambda ξ k :=
  lambda_add_of_pow_eq_one (by rw [pow_mul]; exact h.pow_eq_one) k

/-- For `ξ = 1`, where `N = 1`, all `λ_k` are `-2`. -/
theorem lambda_one (k : ℤ) : lambda 1 k = -2 := by
  unfold lambda
  rw [one_zpow, one_zpow]
  norm_num

/-- For `ξ = i`, where `ξ ^ 4 = 1` and `N = 1`, the numbers `λ_k` are `2 (-1) ^ k`. -/
theorem lambda_I (k : ℤ) : lambda Complex.I k = 2 * (-1) ^ k := by
  unfold lambda
  have h1 : Complex.I ^ (2 * k + 2) = (-1) ^ (k + 1) := by
    rw [show 2 * k + 2 = ((2 : ℕ) : ℤ) * (k + 1) by push_cast; ring, zpow_mul, zpow_natCast,
      Complex.I_sq]
  have h2 : Complex.I ^ (-2 * k - 2) = (-1) ^ (k + 1) := by
    rw [show -2 * k - 2 = ((2 : ℕ) : ℤ) * (-(k + 1)) by push_cast; ring, zpow_mul, zpow_natCast,
      Complex.I_sq, zpow_neg, ← inv_zpow, inv_neg_one]
  rw [h1, h2, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
  ring

/-- When `ξ ^ 2 = i`, so that `ξ ^ 4 = -1` is the primitive second root of unity and `N = 2`, the
numbers `λ_0, λ_1, λ_2, λ_3` are `0, 2, 0, -2`. -/
theorem lambda_of_sq_eq_I {ξ : ℂ} (h : ξ ^ 2 = Complex.I) :
    lambda ξ 0 = 0 ∧ lambda ξ 1 = 2 ∧ lambda ξ 2 = 0 ∧ lambda ξ 3 = -2 := by
  have hξ : ξ ≠ 0 := by
    rintro rfl
    rw [zero_pow two_ne_zero] at h
    exact Complex.I_ne_zero h.symm
  have key : ∀ n : ℕ, lambda ξ (n - 1) = -(Complex.I ^ n + (-Complex.I) ^ n) := by
    intro n
    rw [lambda_natCast_sub_one hξ,
      Chebyshev.eval_C_add_of_mul_eq_one (mul_inv_cancel₀ (pow_ne_zero 2 hξ)) n, h,
      Complex.inv_I]
  have h0 : lambda ξ 0 = -(Complex.I ^ 1 + (-Complex.I) ^ 1) := by
    have := key 1
    rwa [show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num] at this
  have h1 : lambda ξ 1 = -(Complex.I ^ 2 + (-Complex.I) ^ 2) := by
    have := key 2
    rwa [show ((2 : ℕ) : ℤ) - 1 = 1 by norm_num] at this
  have h2 : lambda ξ 2 = -(Complex.I ^ 3 + (-Complex.I) ^ 3) := by
    have := key 3
    rwa [show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num] at this
  have h3 : lambda ξ 3 = -(Complex.I ^ 4 + (-Complex.I) ^ 4) := by
    have := key 4
    rwa [show ((4 : ℕ) : ℤ) - 1 = 3 by norm_num] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h0]
    ring
  · rw [h1]
    linear_combination (-2 : ℂ) * Complex.I_sq
  · rw [h2]
    ring
  · rw [h3]
    linear_combination (-2 : ℂ) * Complex.I_pow_four

/-- **An example in the setting of the source, with `N = 2`.**  The eighth root of unity
`ξ = exp (πi/4)` has `ξ ^ 2 = i`, so that `ξ ^ 4 = -1` is a primitive second root of unity, and
the numbers `λ_0, λ_1, λ_2, λ_3` at this `ξ` are `0, 2, 0, -2`. -/
theorem lambda_exp_pi_div_four :
    IsPrimitiveRoot (Complex.exp (Real.pi / 4 * Complex.I) ^ 4) 2 ∧
      lambda (Complex.exp (Real.pi / 4 * Complex.I)) 0 = 0 ∧
      lambda (Complex.exp (Real.pi / 4 * Complex.I)) 1 = 2 ∧
      lambda (Complex.exp (Real.pi / 4 * Complex.I)) 2 = 0 ∧
      lambda (Complex.exp (Real.pi / 4 * Complex.I)) 3 = -2 := by
  have h : Complex.exp (Real.pi / 4 * Complex.I) ^ 2 = Complex.I := by
    rw [← Complex.exp_nat_mul]
    have e : ((2 : ℕ) : ℂ) * (Real.pi / 4 * Complex.I) = (Real.pi / 2 : ℂ) * Complex.I := by
      push_cast
      ring
    rw [e, Complex.exp_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  have h4 : Complex.exp (Real.pi / 4 * Complex.I) ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, h, Complex.I_sq]
  refine ⟨?_, lambda_of_sq_eq_I h⟩
  rw [h4]
  exact IsPrimitiveRoot.neg_one 0 (by norm_num)

/-! ### Equal values -/

/-- Two of the numbers are equal, `λ_j = λ_k`, exactly when `ξ ^ (2 (j - k)) = 1` or
`ξ ^ (2 (j + k + 2)) = 1`. -/
theorem lambda_eq_lambda_iff {ξ : ℂ} (hξ : ξ ≠ 0) (j k : ℤ) :
    lambda ξ j = lambda ξ k ↔ ξ ^ (2 * (j - k)) = 1 ∨ ξ ^ (2 * (j + k + 2)) = 1 := by
  unfold lambda
  have ha : ξ ^ (2 * j + 2) ≠ 0 := zpow_ne_zero _ hξ
  have hb : ξ ^ (2 * k + 2) ≠ 0 := zpow_ne_zero _ hξ
  have e1 : ξ ^ (-2 * j - 2) = (ξ ^ (2 * j + 2))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    ring
  have e2 : ξ ^ (-2 * k - 2) = (ξ ^ (2 * k + 2))⁻¹ := by
    rw [← zpow_neg]
    congr 1
    ring
  have e3 : ξ ^ (2 * (j - k)) = ξ ^ (2 * j + 2) * (ξ ^ (2 * k + 2))⁻¹ := by
    rw [← zpow_neg, ← zpow_add₀ hξ]
    congr 1
    ring
  have e4 : ξ ^ (2 * (j + k + 2)) = ξ ^ (2 * j + 2) * ξ ^ (2 * k + 2) := by
    rw [← zpow_add₀ hξ]
    congr 1
    ring
  rw [e1, e2, e3, e4, neg_inj]
  generalize ξ ^ (2 * j + 2) = a at ha
  generalize ξ ^ (2 * k + 2) = b at hb
  constructor
  · intro h
    have h' : (a - b) * (a * b - 1) = 0 := by
      field_simp at h
      linear_combination h
    rcases mul_eq_zero.mp h' with h1 | h1
    · left
      rw [sub_eq_zero.mp h1, mul_inv_cancel₀ hb]
    · right
      exact sub_eq_zero.mp h1
  · rintro (h | h)
    · have hab : a = b := by
        field_simp at h
        exact h
      rw [hab]
    · have hab : a = b⁻¹ := eq_inv_of_mul_eq_one_left h
      rw [hab, inv_inv, add_comm]

/-- The first two numbers are different unless `ξ² = 1`: `λ_0 = λ_(-1)` exactly when
`ξ ^ 2 = 1`. -/
theorem lambda_zero_eq_lambda_neg_one_iff {ξ : ℂ} (hξ : ξ ≠ 0) :
    lambda ξ 0 = lambda ξ (-1) ↔ ξ ^ 2 = 1 := by
  rw [lambda_eq_lambda_iff hξ]
  norm_num

end Skein.TwicePuncturedDisc.LambdaSanity
