import Canon.Published3.QuantumSl2.CrossingMatrix
import Canon.Published3.QuantumSl2.RMatrixCoefficient
import Canon.QuantumSl2.RMatrix
import Mathlib

/-!
# Tests for the coefficients of the universal R-matrix of quantum `sl₂`

* They are the coefficients of the library's R-matrix on two weight modules, and up to two quantum
  factorials the coefficients of the divided powers in `Published3.SlTwoCrossing.coeff`.
* The first values, a recursion, and the form as a finite product without quantum factorials.
-/

namespace Published3.RMatrixCoefficientTest

open QuantumGroup QuantumSl2 QuantumSl2.WeightModuleB

open scoped Kronecker

variable {k : Type*} [Field k]

/-- The R-matrix on the tensor product of two weight modules, with these coefficients. -/
theorem rMatrix_eq_sum {s : kˣ} (X Y : WeightModuleB (s ^ 2)) :
    rMatrix X Y = cartan X Y *
      ∑ n ∈ Finset.range (Fintype.card X.ι), rMatrixCoeff (s ^ 2) n • ((X.E ^ n) ⊗ₖ (Y.F ^ n)) := by
  have h : ∀ n, (X.E ⊗ₖ Y.F) ^ n = (X.E ^ n) ⊗ₖ (Y.F ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ (X.E ⊗ₖ Y.F), ih, ← Matrix.mul_kronecker_mul, pow_succ X.E, pow_succ Y.F]
  rw [rMatrix, theta, qExp]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [smul_pow, smul_smul, h, qExpCoeff, rMatrixCoeff, Units.val_inv_eq_inv_val]
  congr 1
  ring

/-- The coefficient of `E^(n) ⊗ F^(n)`, for the divided powers `E^(n) = E ^ n / [n]!` and
`F^(n) = F ^ n / [n]!`. -/
theorem coeff_eq_rMatrixCoeff (A : kˣ) (n : ℕ) (h : qFactorial (A ^ 2) n ≠ 0) :
    SlTwoCrossing.coeff A 1 n = rMatrixCoeff (A ^ 2) n * qFactorial (A ^ 2) n ^ 2 := by
  rw [SlTwoCrossing.coeff, rMatrixCoeff, Nat.choose_two_right]
  simp only [Units.val_one, zpow_one, zpow_neg, Units.val_inv_eq_inv_val]
  generalize ((A ^ 2 : kˣ) : k) - ((A ^ 2 : kˣ) : k)⁻¹ = d
  field_simp

/-- The coefficient of `1` is `1`. -/
theorem rMatrixCoeff_zero (q : kˣ) : rMatrixCoeff q 0 = 1 := by
  simp [rMatrixCoeff]

/-- The coefficient of `E ⊗ F` is `q - q⁻¹`. -/
theorem rMatrixCoeff_one (q : kˣ) : rMatrixCoeff q 1 = (q : k) - (q : k)⁻¹ := by
  simp [rMatrixCoeff]

/-- The coefficient of `E ² ⊗ F ²` over `ℚ` with `q = 2` is `2 (3 / 2) ² / (5 / 2) = 9 / 5`. -/
theorem rMatrixCoeff_two : rMatrixCoeff (Units.mk0 (2 : ℚ) two_ne_zero) 2 = 9 / 5 := by
  rw [rMatrixCoeff, qFactorial_two]
  norm_num

/-- The recursion of the coefficients. -/
theorem rMatrixCoeff_succ (q : kˣ) (n : ℕ) (h : qInt q (n + 1) ≠ 0) :
    qInt q (n + 1) * rMatrixCoeff q (n + 1) =
      (q : k) ^ n * ((q : k) - (q : k)⁻¹) * rMatrixCoeff q n := by
  have h1 : (n + 1) * (n + 1 - 1) / 2 = n * (n - 1) / 2 + n := by
    rw [← Nat.choose_two_right, ← Nat.choose_two_right, Nat.choose_succ_succ' n 1,
      Nat.choose_one_right, add_comm]
  rw [rMatrixCoeff, rMatrixCoeff, qFactorial_succ, h1]
  generalize (q : k) - (q : k)⁻¹ = d
  rcases eq_or_ne (qFactorial q n) 0 with h0 | h0
  · simp [h0]
  · field_simp
    ring

/-- The coefficients as finite products: with `q = A ^ 2` this is the quotient of
`(A - A ^ (-3)) ^ (2 n)` by `(1 - A ^ (-4)) ⋯ (1 - A ^ (-4 n))`. -/
theorem rMatrixCoeff_eq_prod (A : kˣ) (n : ℕ)
    (h : ∀ i ∈ Finset.range n, (1 : k) - (A : k)⁻¹ ^ (4 * (i + 1)) ≠ 0) :
    rMatrixCoeff (A ^ 2) n = ((A : k) - (A : k)⁻¹ ^ 3) ^ (2 * n) /
      ∏ i ∈ Finset.range n, (1 - (A : k)⁻¹ ^ (4 * (i + 1))) := by
  induction n with
  | zero => simp [rMatrixCoeff_zero]
  | succ n ih =>
    have h2 := ih fun i hi => h i (Finset.mem_range.2 (Nat.lt_succ_of_lt (Finset.mem_range.1 hi)))
    have h3 := h n (Finset.self_mem_range_succ n)
    have hA : (A : k) ≠ 0 := A.ne_zero
    have hd : (A : k) ^ 2 - ((A : k) ^ 2)⁻¹ ≠ 0 := by
      intro h0
      refine h 0 (Finset.mem_range.2 n.succ_pos) ?_
      have h1 : (1 : k) - (A : k)⁻¹ ^ (4 * (0 + 1)) =
          ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) * ((A : k) ^ 2)⁻¹ := by
        rw [zero_add, mul_one]
        field_simp
      rw [h1, h0, zero_mul]
    have h4 : ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) * qInt (A ^ 2) (n + 1) =
        (A : k) ^ (2 * (n + 1)) * (1 - (A : k)⁻¹ ^ (4 * (n + 1))) := by
      have h5 := sub_inv_mul_qInt (A ^ 2) (n + 1)
      have h6 : (((A ^ 2) ^ ((n : ℤ) + 1) : kˣ) : k) = (A : k) ^ (2 * (n + 1)) := by
        rw [← Nat.cast_succ, zpow_natCast, ← pow_mul, Units.val_pow_eq_pow_val]
      have h7 : (((A ^ 2) ^ (-((n : ℤ) + 1)) : kˣ) : k) = ((A : k) ^ (2 * (n + 1)))⁻¹ := by
        rw [zpow_neg, Units.val_inv_eq_inv_val, h6]
      rw [h6, h7, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val] at h5
      rw [h5]
      have h8 : (A : k) ^ (2 * (n + 1)) * (A : k)⁻¹ ^ (4 * (n + 1)) =
          ((A : k) ^ (2 * (n + 1)))⁻¹ := by
        have : 4 * (n + 1) = 2 * (n + 1) + 2 * (n + 1) := by ring
        rw [this, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hA, one_pow, one_mul, inv_pow]
      rw [mul_sub, mul_one, h8]
    have h5 : qInt (A ^ 2) (n + 1) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h4
      exact mul_ne_zero (pow_ne_zero _ hA) h3 h4.symm
    have h6 := rMatrixCoeff_succ (A ^ 2) n h5
    have h7 : ((A : k) - (A : k)⁻¹ ^ 3) ^ 2 =
        ((A : k) ^ 2)⁻¹ * ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) ^ 2 := by
      field_simp
    have h8 : (A : k) ^ (2 * (n + 1)) * (1 - (A : k)⁻¹ ^ (4 * (n + 1))) *
        rMatrixCoeff (A ^ 2) (n + 1) =
        (A : k) ^ (2 * n) * ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) ^ 2 * rMatrixCoeff (A ^ 2) n := by
      rw [Units.val_pow_eq_pow_val, ← pow_mul] at h6
      rw [← h4]
      linear_combination ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) * h6
    have h9 : rMatrixCoeff (A ^ 2) (n + 1) = ((A : k) ^ 2)⁻¹ *
        ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) ^ 2 * rMatrixCoeff (A ^ 2) n /
          (1 - (A : k)⁻¹ ^ (4 * (n + 1))) := by
      rw [eq_div_iff h3]
      refine mul_left_cancel₀ (pow_ne_zero (2 * (n + 1)) hA) ?_
      have h10 : (A : k) ^ (2 * (n + 1)) * ((A : k) ^ 2)⁻¹ = (A : k) ^ (2 * n) := by
        rw [mul_add, pow_add, mul_one, mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hA), mul_one]
      linear_combination h8 -
        ((A : k) ^ 2 - ((A : k) ^ 2)⁻¹) ^ 2 * rMatrixCoeff (A ^ 2) n * h10
    rw [Finset.prod_range_succ, mul_add, pow_add, mul_one, h7, h9, h2]
    generalize (1 : k) - (A : k)⁻¹ ^ (4 * (n + 1)) = w
    generalize ∏ i ∈ Finset.range n, ((1 : k) - (A : k)⁻¹ ^ (4 * (i + 1))) = P
    ring

end Published3.RMatrixCoefficientTest
