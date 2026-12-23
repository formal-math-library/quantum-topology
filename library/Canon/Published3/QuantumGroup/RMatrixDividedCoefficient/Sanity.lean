import Canon.Published3.QuantumGroup.RMatrixDividedCoefficient
import Canon.Lemmas.QuantumGroup.QNumberRootOfUnity
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.Algebra
import Canon.Published3.QuantumSl2.CrossingMatrix
import Canon.Published3.QuantumSl2.RMatrixCoefficient
import Canon.QuantumGroup.LusztigRepQuasiR
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the coefficients of divided powers in the universal R-matrix

The coefficients for `v` and for `v⁻¹` belong to inverse series. They are the coefficients of the
library's quasi-R-matrix, of its crossing matrices and, up to quantum factorials, of the R-matrix
written in ordinary powers. The coefficients along a word are those of the product of the series of
its letters. Values are computed for quantum `sl₂` and for a datum with roots of two lengths, and at
a root of unity a coefficient is zero.
-/

namespace Published3

namespace RMatrixDividedCoefficientSanity

open QuantumGroup

section Ring

variable {k : Type*} [CommRing k]

/-- The first coefficients for quantum `sl₂`. -/
theorem first_values (v : kˣ) : rMatrixDividedCoeff v 0 = 1 ∧
    rMatrixDividedCoeff v 1 = (v : k) - (v⁻¹ : kˣ) ∧
      rMatrixDividedCoeff v 2 = v * (v - (v⁻¹ : kˣ)) ^ 2 * (v + (v⁻¹ : kˣ)) := by
  simp [rMatrixDividedCoeff, qFactorial_two]

/-- The coefficients for `v⁻¹` and for `v` belong to inverse series: in the product of the series
the coefficient of the divided powers of order `m + 1` is zero. Here the product of two divided
powers of one element, of orders `s` and `m + 1 - s`, is `[m + 1 choose s]` times the one of order
`m + 1`. -/
theorem sum_inv_mul (v : kˣ) (m : ℕ) : ∑ s ∈ Finset.range (m + 2),
    rMatrixDividedCoeff v⁻¹ s * rMatrixDividedCoeff v (m + 1 - s) * qBinomial v (m + 1) s ^ 2 =
      0 := by
  have e : ∀ s ∈ Finset.range (m + 2), rMatrixDividedCoeff v⁻¹ s *
      rMatrixDividedCoeff v (m + 1 - s) * qBinomial v (m + 1) s ^ 2 =
      ((v : k) - (v⁻¹ : kˣ)) ^ (m + 1) * qFactorial v (m + 1) * (v : k) ^ (m + 1).choose 2 *
        ((-1 : k) ^ s * ((v⁻¹ : kˣ) : k) ^ (m * s) * qBinomial v (m + 1) s) := by
    intro s hs
    have hB := qBinomial_mul_qFactorial v (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
    have h₁ : m * s = s.choose 2 + (s.choose 2 + s * r) := by
      have := Sl2RMatrix.two_mul_choose_two_add s
      have : (m + 1) * s = (s + r) * s := by rw [hr]
      nlinarith
    have hab (n : ℕ) : (v : k) ^ n * ((v⁻¹ : kˣ) : k) ^ n = 1 := by
      rw [← mul_pow, Units.mul_inv, one_pow]
    have h₂ : (((v⁻¹ : kˣ) : k) - v) ^ s = (-1) ^ s * ((v : k) - (v⁻¹ : kˣ)) ^ s := by
      rw [← neg_sub, neg_pow]
    rw [rMatrixDividedCoeff, rMatrixDividedCoeff, inv_inv, h₂, qFactorial_inv, ← hB, h₁, hr,
      Nat.add_sub_cancel_left, Sl2RMatrix.choose_two_add]
    linear_combination (-1 : k) ^ s * ((v : k) - (v⁻¹ : kˣ)) ^ (s + r) * qFactorial v s *
      qFactorial v r * qBinomial v (s + r) s ^ 2 * (v : k) ^ r.choose 2 *
        ((v⁻¹ : kˣ) : k) ^ s.choose 2 * (-hab (s.choose 2 + s * r))
  rw [Finset.sum_congr rfl e, ← Finset.mul_sum, Sl2RMatrix.sum_neg_one_pow_mul_qBinomial, mul_zero]

/-- The coefficients are those of the crossing matrices of quantum `sl₂`, there for `v = A ^ 2`. -/
theorem crossing_coeff (A : kˣ) (n : ℕ) :
    SlTwoCrossing.coeff A 1 n = rMatrixDividedCoeff (A ^ 2) n ∧
      SlTwoCrossing.coeff A (-1) n = rMatrixDividedCoeff (A ^ 2)⁻¹ n := by
  simp [SlTwoCrossing.coeff, rMatrixDividedCoeff, ← inv_pow, ← qFactorial_inv (A ^ 2)]

/-- The coefficients for `v⁻¹` are those of the library's quasi-R-matrix, the inverse of the
R-matrix without its Cartan part. -/
theorem quasiR_coeff (v : kˣ) (n : ℕ) :
    (-1) ^ n * ((v ^ (-(n.choose 2 : ℤ)) : kˣ) : k) * curlyQFactorial v n =
      rMatrixDividedCoeff v⁻¹ n := by
  have h : curlyQFactorial v n = ((v : k) - (v⁻¹ : kˣ)) ^ n * qFactorial v n := by
    induction n with
    | zero => simp [curlyQFactorial]
    | succ n ih =>
      have h₁ := sub_inv_mul_qInt v ((n + 1 : ℕ) : ℤ)
      rw [zpow_neg, zpow_natCast] at h₁
      rw [curlyQFactorial, Finset.prod_range_succ, ← curlyQFactorial, ih, qFactorial_succ, ← h₁]
      push_cast
      ring
  rw [h, rMatrixDividedCoeff, qFactorial_inv, inv_inv, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val, ← neg_sub (v : k), neg_pow ((v : k) - (v⁻¹ : kˣ))]
  ring

/-- A product of finite sums is the sum of the products. -/
theorem prod_ofFn_sum {A : Type*} [Ring A] [Algebra k A] (N l : ℕ) (c : Fin l → ℕ → k)
    (x : Fin l → ℕ → A) : (List.ofFn fun r => ∑ n : Fin N, c r n • x r n).prod =
      ∑ n : Fin l → Fin N, (∏ r, c r (n r)) • (List.ofFn fun r => x r (n r)).prod := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type, List.ofFn_succ,
      List.prod_cons, ih, Finset.sum_mul_sum]
    simp [Fin.prod_univ_succ, smul_smul, mul_comm]

/-- The product formula: multiply one series for each letter `i` of the word, with the coefficients
of quantum `sl₂` for `v ^ d i`. The coefficient of a product of terms of these series is the one
along the word. -/
theorem prod_series {I : Type*} (C : CartanDatum I) (v : kˣ) {A : Type*} [Ring A] [Algebra k A]
    (N : ℕ) (w : List I) (x : Fin w.length → ℕ → A) :
    (List.ofFn fun r => ∑ n : Fin N, rMatrixDividedCoeff (v ^ C.d (w.get r)) n • x r n).prod =
      ∑ n : Fin w.length → Fin N, rMatrixWordCoeff C v w (fun r => n r) •
        (List.ofFn fun r => x r (n r)).prod :=
  prod_ofFn_sum N w.length (fun r n => rMatrixDividedCoeff (v ^ C.d (w.get r)) n) x

/-- At a root of unity, `v ^ p = 1` and `v ^ 2 ≠ 1`, the coefficient of order `p` is zero. -/
theorem eq_zero_of_pow_eq_one [IsDomain k] (v : kˣ) {p : ℕ} (hp : 0 < p) (h₁ : v ^ p = 1)
    (h₂ : v ^ 2 ≠ 1) : rMatrixDividedCoeff v p = 0 := by
  rw [rMatrixDividedCoeff, qFactorial_eq_zero_of_pow_eq_one v p hp h₁ h₂, mul_zero]

end Ring

/-- Over a field the coefficient of the ordinary powers is the one of the divided powers, divided by
the square of the quantum factorial. -/
theorem rMatrixCoeff_eq {k : Type*} [Field k] (v : kˣ) (n : ℕ) :
    rMatrixCoeff v n = rMatrixDividedCoeff v n / qFactorial v n ^ 2 := by
  rw [rMatrixCoeff, rMatrixDividedCoeff, Nat.choose_two_right, Units.val_inv_eq_inv_val, sq,
    mul_div_mul_comm]
  by_cases h : qFactorial v n = 0
  · simp [h]
  · rw [div_self h, mul_one]

/-- The coefficient of order `2` for quantum `sl₂` over `ℚ` with `v = 2`. -/
theorem rMatrixDividedCoeff_two :
    rMatrixDividedCoeff (Units.mk0 (2 : ℚ) two_ne_zero) 2 = 45 / 4 := by
  rw [(first_values _).2.2]
  norm_num

/-- A coefficient along a word of two letters over `ℚ` with `v = 2`, for a Cartan datum of type
`B₂`: the letters give the coefficients `2 - 1 / 2` and `4 - 1 / 4`. -/
theorem exists_rMatrixWordCoeff_eq : ∃ C : CartanDatum (Fin 2), C.d 0 = 1 ∧ C.d 1 = 2 ∧
    rMatrixWordCoeff C (Units.mk0 (2 : ℚ) two_ne_zero) [0, 1] ![1, 1] = 45 / 8 := by
  refine ⟨⟨!![2, -2; -1, 2], ![1, 2], by decide, fun i j => ?_, by decide, by decide⟩, rfl, rfl, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp
  · simp [rMatrixWordCoeff, rMatrixDividedCoeff, Fin.prod_univ_succ]
    norm_num

end RMatrixDividedCoefficientSanity

end Published3
