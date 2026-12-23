import Canon.Published3.JonesFunction.Unknot
import Canon.Lemmas.QHolonomic.RecurrenceCriteria
import Canon.Lemmas.QuantumGroup.QNumber

/-!
# Tests for the recurrence polynomial of the unknot

The polynomial annihilates the sequence of the quantum integers, the coloured Jones function of the
unknot, and it is a recurrence polynomial of it in the sense of
`QHolonomic.IsRecurrencePolynomial`, so that no operator of degree `0` in `L` annihilates it; at
`t = -1` it is `(M² - 1) (L - 1)`; it does not annihilate the constant sequence `1`.
-/

namespace Published3.JonesFunction

open Polynomial QHolonomic

variable {R : Type*} [CommRing R]

/-- The recurrence of the quantum integers in `t²` that the polynomial encodes:
`t² (t^{4n} - 1) [n + 1] = (t^{4n + 4} - 1) [n]`. -/
theorem unknotRecurrence_qInt (t : Rˣ) (n : ℤ) :
    (t : R) ^ 2 * (((t ^ (4 * n) : Rˣ) : R) - 1) * QuantumGroup.qInt (t ^ 2) (n + 1) =
      (((t ^ (4 * n + 4) : Rˣ) : R) - 1) * QuantumGroup.qInt (t ^ 2) n := by
  have h := QuantumGroup.sub_inv_mul_qInt (t ^ 2) n
  have e1 : ((t ^ (4 * n + 4) : Rˣ) : R) = (t : R) ^ 4 * ((t ^ (4 * n) : Rˣ) : R) := by
    rw [zpow_add, Units.val_mul, mul_comm]
    norm_cast
  have e2 (m : ℤ) : (((t ^ 2) ^ m : Rˣ) : R) = ((t ^ (2 * m) : Rˣ) : R) := by
    rw [← zpow_natCast, ← zpow_mul]
    norm_cast
  have e3 : ((t ^ (4 * n) : Rˣ) : R) * ((t ^ (2 * (-n)) : Rˣ) : R) = ((t ^ (2 * n) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    ring
  have e4 : ((t ^ 2 : Rˣ) : R) * (((t ^ 2 : Rˣ)⁻¹ : Rˣ) : R) = 1 := Units.mul_inv _
  rw [e2, e2] at h
  rw [QuantumGroup.qInt_add_one, e1, e2]
  push_cast at *
  linear_combination (t : R) ^ 2 * e3 - (t : R) ^ 2 * h - QuantumGroup.qInt (t ^ 2) n * e4

/-- The value of the operator of the polynomial on a function: at `n` it is
`t² (t^{4n} - 1) f(n + 1) - (t^{4n + 4} - 1) f(n)`. -/
theorem torusAction_unknotRecurrence (t : Rˣ) (f : ℤ → R) (n : ℤ) :
    torusAction t (polynomialOperator t (unknotRecurrence t)) f n =
      (t : R) ^ 2 * (((t ^ (4 * n) : Rˣ) : R) - 1) * f (n + 1) -
        (((t ^ (4 * n + 4) : Rˣ) : R) - 1) * f n := by
  have h : (unknotRecurrence t).natDegree < 2 := by
    rw [unknotRecurrence]
    exact lt_of_le_of_lt (b := 1) (by compute_degree) (by norm_num)
  have e1 : ((t ^ (2 * n) : Rˣ) : R) ^ 2 = ((t ^ (4 * n) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast, ← zpow_mul]
    congr 2
    push_cast
    ring
  have e2 : ((t ^ (4 * n + 4) : Rˣ) : R) = (t : R) ^ 4 * ((t ^ (4 * n) : Rˣ) : R) := by
    rw [zpow_add, Units.val_mul, mul_comm]
    norm_cast
  have c0 : (unknotRecurrence t).coeff 0 = -(C ((t : R) ^ 4) * X ^ 2 - 1) := by
    rw [unknotRecurrence, coeff_sub, coeff_C_mul, coeff_X_zero, mul_zero, coeff_C_zero, zero_sub]
  have c1 : (unknotRecurrence t).coeff 1 = C ((t : R) ^ 2) * (X ^ 2 - 1) := by
    rw [unknotRecurrence, coeff_sub, coeff_C_mul, coeff_X_one, mul_one,
      coeff_C_of_ne_zero one_ne_zero, sub_zero]
  rw [← polyOp_eq_polynomialOperator, torusAction_polyOp_range t _ f n 2 h, e2, ← e1,
    Finset.sum_range_succ, Finset.sum_range_one, c0, c1]
  simp only [eval_neg, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_one, Nat.cast_zero,
    add_zero, Nat.cast_one]
  ring

/-- The operator of the polynomial lies in the recurrence ideal of the coloured Jones function of
the unknot. -/
theorem polynomialOperator_unknotRecurrence_mem (t : Rˣ) :
    polynomialOperator t (unknotRecurrence t) ∈ recurrenceIdeal t (QuantumGroup.qInt (t ^ 2)) := by
  rw [mem_recurrenceIdeal]
  funext n
  rw [torusAction_unknotRecurrence, unknotRecurrence_qInt, sub_self, Pi.zero_apply]

/-- If `t` is no root of unity, it is a recurrence polynomial of that function: it generates the
extension of the recurrence ideal, its coefficients have no common factor, and its degree in `L` is
the least possible. -/
theorem isRecurrencePolynomial_unknotRecurrence [IsDomain R] (t : Rˣ)
    (ht : ∀ k : ℤ, t ^ k = 1 → k = 0) :
    IsRecurrencePolynomial t (QuantumGroup.qInt (t ^ 2)) (unknotRecurrence t) := by
  have h : unknotRecurrence t = unknotPoly t := by
    simp [unknotRecurrence, unknotPoly]
  rw [h, isRecurrencePolynomial_iff_generatesRecurrence]
  exact ⟨(generatesRecurrence_iff_span_ofPolynomial t _ _).mpr (span_unknotPoly t ht),
    unknotPoly_isPrimitive t (fun h => by have := ht 4 (by exact_mod_cast h); omega),
    fun β hβ => natDegree_le_of_span_eq t (unknotPoly_coeff_zero_ne_zero t)
      ((span_unknotPoly t ht).trans
        ((generatesRecurrence_iff_span_ofPolynomial t _ β).mp hβ).symm)⟩

/-- Value. At `t = -1` the polynomial is `(M² - 1) (L - 1)`, and `L - 1` is the factor of the
abelian representations in the `A`-polynomial. -/
theorem unknotRecurrence_neg_one :
    unknotRecurrence (-1 : ℤˣ) = C (X ^ 2 - 1) * (X - 1) := by
  simp only [unknotRecurrence, Units.val_neg, Units.val_one]
  norm_num
  ring

/-- Non-example. At `t = 2` the operator does not annihilate the constant function `1`. -/
theorem not_mem_recurrenceIdeal_one :
    polynomialOperator (Units.mk0 (2 : ℚ) two_ne_zero)
        (unknotRecurrence (Units.mk0 (2 : ℚ) two_ne_zero)) ∉
      recurrenceIdeal (Units.mk0 (2 : ℚ) two_ne_zero) (fun _ => 1) := by
  intro h
  rw [mem_recurrenceIdeal] at h
  have h0 := congrFun h 0
  rw [torusAction_unknotRecurrence] at h0
  norm_num at h0

end Published3.JonesFunction
