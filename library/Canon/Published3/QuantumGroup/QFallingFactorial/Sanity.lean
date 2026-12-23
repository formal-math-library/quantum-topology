/-
Tests of the quantum falling factorial.
-/
import Canon.Published3.QuantumGroup.QFallingFactorial
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# The quantum falling factorial, tested

For a natural number `n` it is the quantum binomial coefficient times the quantum factorial of `j`:
so it is `[n]!` for `j = n` and zero for `j > n`.  At `v = 1` it is the falling factorial of
Mathlib, and without the denominators `v - v⁻¹` it is Habiro's product `{x} {x - 1} ⋯ {x - j + 1}`.
-/

namespace Published3.QuantumGroup.QFallingFactorialSanity

section Ring

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- For a natural number it is the quantum binomial coefficient times `[j]!`. -/
theorem eq_qBinomial_mul_qFactorial (n j : ℕ) : qFallingFactorial v n j =
    _root_.QuantumGroup.qBinomial v n j * _root_.QuantumGroup.qFactorial v j := by
  induction j with
  | zero => simp [qFallingFactorial]
  | succ j ih =>
    have h := _root_.QuantumGroup.qInt_mul_qBinomial_succ v n j
    rw [qFallingFactorial] at ih ⊢
    rw [Finset.prod_range_succ, ih, _root_.QuantumGroup.qFactorial_succ]
    linear_combination -_root_.QuantumGroup.qFactorial v j * h

/-- The product of all `n` factors is the quantum factorial. -/
theorem self (n : ℕ) : qFallingFactorial v n n = _root_.QuantumGroup.qFactorial v n := by
  rw [eq_qBinomial_mul_qFactorial, _root_.QuantumGroup.qBinomial_self, one_mul]

/-- It vanishes when the product passes through `[0]`. -/
theorem eq_zero_of_lt {n j : ℕ} (h : n < j) : qFallingFactorial v n j = 0 := by
  rw [eq_qBinomial_mul_qFactorial, _root_.QuantumGroup.qBinomial_eq_zero_of_lt v h, zero_mul]

/-- At `-1` it is the quantum factorial up to sign. -/
theorem neg_one (j : ℕ) :
    qFallingFactorial v (-1) j = (-1) ^ j * _root_.QuantumGroup.qFactorial v j := by
  induction j with
  | zero => simp [qFallingFactorial]
  | succ j ih =>
    rw [qFallingFactorial] at ih ⊢
    rw [Finset.prod_range_succ, ih, _root_.QuantumGroup.qFactorial_succ,
      show (-1 - (j : ℤ)) = -((j : ℤ) + 1) by ring, _root_.QuantumGroup.qInt_neg]
    ring

/-- At `v = 1` it is the falling factorial `x (x - 1) ⋯ (x - j + 1)`. -/
theorem one_unit (x : ℤ) (j : ℕ) :
    qFallingFactorial (1 : Rˣ) x j = ((descPochhammer ℤ j).eval x : ℤ) := by
  rw [descPochhammer_eval_eq_prod_range, Int.cast_prod]
  exact Finset.prod_congr rfl fun i _ => _root_.QuantumGroup.qInt_one_unit _

/-- Times the power of `v - v⁻¹` it is the product of the numbers `v^n - v^(-n)` for `n = x`, …,
`x - j + 1`. -/
theorem sub_inv_pow_mul (x : ℤ) (j : ℕ) :
    ((v : R) - ((v⁻¹ : Rˣ) : R)) ^ j * qFallingFactorial v x j = balancedFallingProd v x j := by
  rw [qFallingFactorial, balancedFallingProd, Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => _root_.QuantumGroup.sub_inv_mul_qInt v _

end Ring

/-- At `v = 2` one has `[3] [2] = (21 / 4) (5 / 2) = 105 / 8`. -/
theorem three_two : qFallingFactorial (Units.mk0 (2 : ℚ) two_ne_zero) 3 2 = 105 / 8 := by
  have h2 : ((Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ) : ℚ) -
      (Units.mk0 (2 : ℚ) two_ne_zero : ℚˣ)⁻¹ ≠ 0 := by
    norm_num
  simp only [qFallingFactorial, Finset.prod_range_succ, Finset.prod_range_zero,
    _root_.QuantumGroup.qInt_eq_div _ h2, Units.val_mk0]
  norm_num [zpow_neg, zpow_ofNat]

end Published3.QuantumGroup.QFallingFactorialSanity
