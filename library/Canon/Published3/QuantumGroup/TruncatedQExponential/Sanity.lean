import Canon.Published3.QuantumGroup.TruncatedQExponential
import Canon.Lemmas.QuantumGroup.RMatrix.QExpDivided
import Canon.Published3.QuantumGroup.QExponentialSeries
import Canon.Published3.QuantumSl2.RMatrixCoefficient
import Canon.QuantumGroup.QExponential
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.RingTheory.PowerSeries.Trunc

/-!
# Tests for the truncated `q`-exponential

It is the value of the truncated `q`-exponential series. On elements whose `N`-th power is zero it
is the library's `q`-exponential, and with the base `v⁻²` it has the coefficients of the R-matrix of
quantum `sl₂`. It satisfies the difference equation of the `q`-exponential. For the base `1` it is a
partial sum of the exponential series, and for the base `-1`, where `(2)_t = 0`, it has no more than
two terms. One value is computed.
-/

namespace Published3

namespace TruncatedQExpSanity

section Field

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

/-- If `x ^ N = 0`, then the first `N` terms give the library's `q`-exponential, in every
topology. -/
theorem qExponential_eq [TopologicalSpace A] (t : k) {N : ℕ} {x : A} (hx : x ^ N = 0) :
    QuantumGroup.qExponential t x = truncatedQExp t N x := by
  refine (tsum_eq_sum fun m hm => ?_).trans (Finset.sum_congr rfl fun m _ => ?_)
  · rw [pow_eq_zero_of_le (by simpa using hm) hx, mul_zero]
  · rw [Algebra.smul_def]
    congr 1
    generalize ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), t ^ l = p
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · exact Ring.inverse_unit (Units.map (algebraMap k A).toMonoidHom (Units.mk0 p hp))

/-- It is the value at `x` of the truncation of the `q`-exponential series. -/
theorem eq_aeval_trunc (t : k) (N : ℕ) (x : A) :
    truncatedQExp t N x = Polynomial.aeval x (PowerSeries.trunc N (qExpSeries t)) := by
  rw [PowerSeries.trunc_apply, map_sum, Nat.Ico_zero_eq_range]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.aeval_monomial, qExpSeries, PowerSeries.coeff_mk, Ring.inverse_eq_inv',
    Algebra.smul_def]

/-- With the base `v⁻²` the `q`-exponential of `(v - v⁻¹) w` has the coefficients of the R-matrix of
quantum `sl₂`, where `w = E ⊗ F`. -/
theorem eq_sum_rMatrixCoeff (v : kˣ) (N : ℕ) (w : A) :
    truncatedQExp ((v ^ (-2 : ℤ) : kˣ) : k) N (((v : k) - (v : k)⁻¹) • w) =
      ∑ n ∈ Finset.range N, rMatrixCoeff v n • w ^ n := by
  refine Finset.sum_congr rfl fun n _ => ?_
  have hv : (v : k) ^ (n * (n - 1) / 2) ≠ 0 := pow_ne_zero _ v.ne_zero
  rw [rMatrixCoeff, QuantumGroup.qFactorial_eq_pow_choose_mul_prod, Nat.choose_two_right, smul_pow,
    smul_smul, Units.val_pow_eq_pow_val, mul_div_mul_left _ _ hv, div_eq_inv_mul]

/-- The difference equation `exp (x) - exp (t x) = (1 - t) x exp (x)`, in which the factor on the
right has one term less, as long as the numbers `(m)_t` are not zero. -/
theorem sub_dilation (t : k) (N : ℕ)
    (ht : ∀ m ∈ Finset.range N, ∑ l ∈ Finset.range (m + 1), t ^ l ≠ 0) (x : A) :
    truncatedQExp t (N + 1) x - truncatedQExp t (N + 1) (t • x) =
      (1 - t) • (x * truncatedQExp t N x) := by
  rw [truncatedQExp, truncatedQExp, truncatedQExp, ← Finset.sum_sub_distrib, Finset.sum_range_succ',
    Finset.mul_sum, Finset.smul_sum]
  simp only [Finset.range_zero, Finset.prod_empty, inv_one, pow_zero, sub_self, add_zero]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h := ht m hm
  have e : x ^ (m + 1) - t ^ (m + 1) • x ^ (m + 1) = (1 - t ^ (m + 1)) • x ^ (m + 1) := by
    rw [sub_smul, one_smul]
  rw [smul_pow, ← smul_sub, mul_smul_comm, ← pow_succ', smul_smul, e, smul_smul,
    ← mul_neg_geom_sum, Finset.prod_range_succ, mul_inv]
  congr 1
  field_simp

/-- For the base `1` it is a partial sum of the exponential series. -/
theorem base_one (N : ℕ) (x : A) : truncatedQExp (1 : k) N x =
    ∑ m ∈ Finset.range N, ((m.factorial : k)⁻¹) • x ^ m := by
  simp [truncatedQExp, ← Finset.prod_range_add_one_eq_factorial]

/-- For the base `-1` no term after the second is left, since `(2)_t = 1 + t = 0`. -/
theorem base_neg_one (N : ℕ) (x : A) : truncatedQExp (-1 : k) (N + 2) x = 1 + x := by
  rw [truncatedQExp, Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp [add_comm]
  · intro m _
    rw [Finset.prod_eq_zero (i := 1) (by simp) (by simp [Finset.sum_range_succ]), inv_zero,
      zero_smul]

end Field

/-- The first three terms at `1` for the base `2`. -/
theorem truncatedQExp_two : truncatedQExp (2 : ℚ) 3 (1 : ℚ) = 7 / 3 := by
  norm_num [truncatedQExp, Finset.sum_range_succ, Finset.prod_range_succ]

end TruncatedQExpSanity

end Published3
