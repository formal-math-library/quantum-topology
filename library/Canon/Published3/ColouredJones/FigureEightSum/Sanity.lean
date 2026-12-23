import Canon.Published3.ColouredJones.FigureEightSum
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Published3.ColouredJones.TrefoilSum
import Canon.Published3.JonesFunction.FigureEight.Sanity
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.FieldSimp

/-!
# Tests for the formula of Habiro and Lê

The values for the colours `1` and `2`, which are those of the Jones polynomial; the form of the
formula with quotients of factorials; the invariant does not change under `q ↦ q⁻¹`; times the
quantum integer `[N]` it is the coloured Jones function of the figure-eight knot; the values in
Kashaev's volume conjecture; the value of the trefoil is another one.
-/

namespace Published3.FigureEightSumSanity

open Finset

variable {R : Type*} [CommRing R] (s : Rˣ)

/-- The colour `1` has the value `1`. -/
theorem figureEightSum_one : figureEightSum s 1 = 1 := by
  simp [figureEightSum]

/-- The colour `2` gives the Jones polynomial `q² - q + 1 - q⁻¹ + q⁻²` of the figure-eight knot. -/
theorem figureEightSum_two : figureEightSum s 2 =
    (s : R) ^ 4 - (s : R) ^ 2 + 1 - ((s⁻¹ : Rˣ) : R) ^ 2 + ((s⁻¹ : Rˣ) : R) ^ 4 := by
  have h : (s : R) * ((s⁻¹ : Rˣ) : R) = 1 := s.mul_inv
  have h1 : balancedNum s (((2 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) = (s : R) - ((s⁻¹ : Rˣ) : R) := by
    norm_num [balancedNum]
  have h3 : balancedNum s (((2 : ℕ) : ℤ) + ((1 : ℕ) : ℤ)) =
      (s : R) ^ 3 - ((s⁻¹ : Rˣ) : R) ^ 3 := by
    rw [balancedNum, zpow_neg, ← inv_zpow]
    norm_num [zpow_ofNat]
  rw [figureEightSum, sum_range_succ, sum_range_one, Icc_self, prod_singleton, h1, h3]
  simp only [Icc_eq_empty_of_lt Nat.zero_lt_one, prod_empty]
  linear_combination (-(s : R) ^ 2 - ((s⁻¹ : Rˣ) : R) ^ 2) * h

/-- **Factorials**: `{N}` times the sum is the sum over `j < N` of the products
`{N + j} {N + j - 1} ⋯ {N - j}`, the quotients `{N + j}! / {N - 1 - j}!`. -/
theorem balancedNum_mul_figureEightSum (N : ℕ) : balancedNum s N * figureEightSum s N =
    ∑ j ∈ range N, balancedFallingProd s (N + j) (2 * j + 1) := by
  rw [figureEightSum, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  clear * -
  induction j with
  | zero => simp [balancedFallingProd]
  | succ j ih =>
    have h : balancedFallingProd s (N + (j + 1 : ℕ)) (2 * (j + 1) + 1) =
        balancedNum s (N + (j + 1 : ℕ)) * balancedFallingProd s (N + j) (2 * j + 1) *
          balancedNum s (N - (j + 1 : ℕ)) := by
      rw [balancedFallingProd, show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, prod_range_succ,
        prod_range_succ', balancedFallingProd, Nat.cast_zero, sub_zero, mul_comm (∏ _ ∈ _, _)]
      have h1 (i : ℕ) : (N : ℤ) + (j + 1 : ℕ) - (i + 1 : ℕ) = N + j - i := by
        push_cast
        ring
      have h2 : (N : ℤ) + j - (2 * j + 1 : ℕ) = N - (j + 1 : ℕ) := by
        push_cast
        ring
      simp only [h1, h2]
    rw [prod_Icc_succ_top (Nat.le_add_left 1 j), ← mul_assoc, ih, h]
    ring

/-- The figure-eight knot is its own mirror image: the sum does not change under `q ↦ q⁻¹`. -/
theorem figureEightSum_inv (N : ℕ) : figureEightSum s⁻¹ N = figureEightSum s N := by
  have h (i : ℤ) : balancedNum s⁻¹ i = -balancedNum s i := by
    rw [balancedNum, balancedNum, inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, neg_neg, neg_sub]
  simp only [figureEightSum, h, neg_mul_neg]

/-- **The coloured Jones function** of the figure-eight knot is the quantum integer `[N]` times the
sum. -/
theorem figureEight_eq (t : Rˣ) (N : ℕ) :
    JonesFunction.figureEight t N = QuantumGroup.qInt (t ^ 2) N * figureEightSum (t ^ 2) N := by
  have h1 : (t ^ 2) ^ 2 = t ^ 4 := by rw [← pow_mul]
  have h2 : (t ^ 2) ^ (2 * (N : ℤ)) = t ^ (4 * (N : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
    ring_nf
  rw [JonesFunction.figureEight, figureEightSum, Int.natAbs_natCast]
  refine congrArg _ (sum_congr rfl fun j _ => ?_)
  have h3 (f : ℕ → R) : ∏ k ∈ Icc 1 j, f k = ∏ i ∈ range j, f (i + 1) := by
    rw [range_eq_Ico, prod_Ico_add' f 0 j 1]
    rfl
  rw [← h1, ← h2, JonesFunction.cyclotomicFactor_eq_prod_brackets, h3]
  refine prod_congr rfl fun i _ => ?_
  rw [mul_comm, balancedNum, balancedNum, Nat.cast_succ]

/-- **The values in the volume conjecture**: at the root of unity `q = exp (2πi / N)` the factors
are the numbers `4 sin² (kπ / N)`. -/
theorem figureEightSum_root (N : ℕ) (hN : N ≠ 0) :
    figureEightSum (Units.mk0 (Complex.exp (Real.pi * Complex.I / N)) (Complex.exp_ne_zero _)) N =
      ((∑ j ∈ range N, ∏ k ∈ Icc 1 j, 4 * Real.sin (k * Real.pi / N) ^ 2 : ℝ) : ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h (m : ℤ) : balancedNum (Units.mk0 (Complex.exp (Real.pi * Complex.I / N))
      (Complex.exp_ne_zero _)) m = 2 * Complex.sin (m * Real.pi / N) * Complex.I := by
    rw [balancedNum, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
      ← Complex.exp_int_mul, ← Complex.exp_int_mul, Complex.two_sin, mul_assoc, Complex.I_mul_I]
    push_cast
    ring_nf
  rw [figureEightSum]
  push_cast
  refine sum_congr rfl fun j _ => prod_congr rfl fun k _ => ?_
  rw [h, h]
  push_cast
  have h1 : ((N : ℂ) - k) * Real.pi / N = Real.pi - k * Real.pi / N := by field_simp
  have h2 : ((N : ℂ) + k) * Real.pi / N = k * Real.pi / N + Real.pi := by
    field_simp
    ring
  rw [h1, h2, Complex.sin_pi_sub, Complex.sin_add_pi]
  linear_combination (-4 * Complex.sin (k * Real.pi / N) ^ 2) * Complex.I_mul_I

/-- At `q = 4` the colour `2` tells the figure-eight knot from the trefoil. -/
theorem figureEightSum_ne_leftTrefoilSum :
    figureEightSum (Units.mk0 (2 : ℚ) two_ne_zero) 2 = 205 / 16 ∧
      leftTrefoilSum (Units.mk0 (4 : ℚ) four_ne_zero) 2 = -188 := by
  constructor
  · rw [figureEightSum_two]
    norm_num
  · rw [leftTrefoilSum, sum_range_succ, sum_range_one]
    norm_num [Ring.qPochhammer, prod_range_succ, zpow_neg]

end Published3.FigureEightSumSanity
