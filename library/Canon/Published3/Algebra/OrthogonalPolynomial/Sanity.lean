/-
Tests for orthogonal polynomials.
-/
import Canon.Published3.Algebra.OrthogonalPolynomial
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Tests for orthogonal polynomials

A linear map `L` from polynomials to scalars, such as the integral over a measure, has the moments
`L (Xᵏ)`.

* The polynomial of degree `n` is orthogonal to all polynomials of smaller degree.  Up to a factor
  it is the only one of degree `n`, unless the Hankel determinant vanishes.
* The Lebesgue measure of the interval `[-1, 1]` gives the Legendre polynomials.
-/

namespace Published3.OrthogonalPolynomialSanity

open Matrix Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial, expanded along the last row. -/
private theorem orthogonalPolynomial_eq_sum (m : ℕ → R) (n : ℕ) :
    orthogonalPolynomial m n = ∑ j : Fin (n + 1), C ((-1) ^ (n + j : ℕ) *
      ((hankelMatrix m (n + 1) (n + 1)).submatrix (Fin.last n).succAbove j.succAbove).det) *
        X ^ (j : ℕ) := by
  rw [orthogonalPolynomial, det_succ_row _ (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : C ((hankelMatrix m (n + 1) (n + 1)).submatrix (Fin.last n).succAbove j.succAbove).det =
      ((hankelMatrix (fun k => C (m k)) (n + 1) (n + 1)).submatrix (Fin.last n).succAbove
        j.succAbove).det := by
    rw [RingHom.map_det]
    congr 1
  rw [submatrix_updateRow_succAbove, updateRow_self, C_mul, C_pow, C_neg, C_1, h, Fin.val_last]
  ring

/-- The pairing with a polynomial `q` replaces the last row. -/
private theorem apply_mul (L : R[X] →ₗ[R] R) (n : ℕ) (q : R[X]) :
    L (orthogonalPolynomial (fun k => L (X ^ k)) n * q) =
      ((hankelMatrix (fun k => L (X ^ k)) (n + 1) (n + 1)).updateRow (Fin.last n)
        fun j => L (X ^ (j : ℕ) * q)).det := by
  rw [orthogonalPolynomial_eq_sum, det_succ_row _ (Fin.last n), Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [submatrix_updateRow_succAbove, updateRow_self, mul_assoc, ← smul_eq_C_mul, map_smul,
    smul_eq_mul, Fin.val_last]
  ring

/-- The degree is at most `n`. -/
theorem natDegree_orthogonalPolynomial_le (m : ℕ → R) (n : ℕ) :
    (orthogonalPolynomial m n).natDegree ≤ n := by
  rw [orthogonalPolynomial_eq_sum]
  exact natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ j.2)

/-- The coefficient of degree `n` is the determinant of the Hankel matrix with `n` rows. -/
theorem coeff_orthogonalPolynomial (m : ℕ → R) (n : ℕ) :
    (orthogonalPolynomial m n).coeff n = (hankelMatrix m n n).det := by
  rw [orthogonalPolynomial_eq_sum, finsetSum_coeff, Finset.sum_eq_single (Fin.last n)]
  · rw [coeff_C_mul_X_pow, if_pos (Fin.val_last n).symm, Fin.val_last, Even.neg_one_pow ⟨n, rfl⟩,
      one_mul, Fin.succAbove_last]
    rfl
  · intro j _ hj
    rw [coeff_C_mul_X_pow, if_neg fun h => hj (Fin.ext h.symm)]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- **The polynomial of degree `n` is orthogonal to the polynomials of smaller degree.** -/
theorem apply_orthogonalPolynomial_mul (L : R[X] →ₗ[R] R) {n : ℕ} {q : R[X]} (hq : q.degree < n) :
    L (orthogonalPolynomial (fun k => L (X ^ k)) n * q) = 0 := by
  classical
  have h : degreeLT R n ≤
      LinearMap.ker (L ∘ₗ LinearMap.mulLeft R (orthogonalPolynomial (fun k => L (X ^ k)) n)) := by
    rw [degreeLT_eq_span_X_pow, Submodule.span_le]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    have hk' : (⟨k, (Finset.mem_range.1 hk).trans n.lt_succ_self⟩ : Fin (n + 1)) ≠ Fin.last n :=
      fun h => (Finset.mem_range.1 hk).ne (congrArg Fin.val h)
    refine (apply_mul L n _).trans (det_zero_of_row_eq hk' (funext fun j => ?_))
    rw [updateRow_self, updateRow_ne hk', ← pow_add, add_comm (j : ℕ)]
    rfl
  exact h (mem_degreeLT.2 hq)

/-- The pairing of the polynomial of degree `n` with `Xⁿ` is the next Hankel determinant. -/
theorem apply_orthogonalPolynomial_mul_X_pow (L : R[X] →ₗ[R] R) (n : ℕ) :
    L (orthogonalPolynomial (fun k => L (X ^ k)) n * X ^ n) =
      (hankelMatrix (fun k => L (X ^ k)) (n + 1) (n + 1)).det := by
  rw [apply_mul]
  congr 1
  refine (congrArg _ (funext fun j => ?_)).trans (updateRow_eq_self _ (Fin.last n))
  rw [← pow_add, add_comm]
  rfl

/-- **Uniqueness.** If the Hankel determinant is not zero, every polynomial of degree at most `n`
that is orthogonal to the polynomials of smaller degree is a multiple of this one. -/
theorem smul_eq_smul_orthogonalPolynomial [IsDomain R] (L : R[X] →ₗ[R] R) {n : ℕ} {q : R[X]}
    (h : (hankelMatrix (fun k => L (X ^ k)) n n).det ≠ 0) (hq : q.natDegree ≤ n)
    (hL : ∀ k < n, L (q * X ^ k) = 0) :
    (hankelMatrix (fun k => L (X ^ k)) n n).det • q =
      q.coeff n • orthogonalPolynomial (fun k => L (X ^ k)) n := by
  set P := orthogonalPolynomial (fun k => L (X ^ k)) n with hP
  set H := (hankelMatrix (fun k => L (X ^ k)) n n).det
  rw [← sub_eq_zero]
  set r := H • q - q.coeff n • P with hr
  have hr0 (i : ℕ) (hi : n ≤ i) : r.coeff i = 0 := by
    rcases hi.eq_or_lt with rfl | hi
    · rw [hr, coeff_sub, coeff_smul, coeff_smul, hP, coeff_orthogonalPolynomial, smul_eq_mul,
        smul_eq_mul, mul_comm, sub_self]
    · rw [hr, coeff_sub, coeff_smul, coeff_smul, coeff_eq_zero_of_natDegree_lt (hq.trans_lt hi),
        coeff_eq_zero_of_natDegree_lt ((natDegree_orthogonalPolynomial_le _ _).trans_lt hi),
        smul_zero, smul_zero, sub_self]
  have hsum : r = ∑ j : Fin n, C (r.coeff j) * X ^ (j : ℕ) := by
    ext i
    rw [finsetSum_coeff]
    simp only [coeff_C_mul_X_pow]
    by_cases hi : i < n
    · rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ hj => if_neg fun h => hj (Fin.ext h.symm))
        fun h => (h (Finset.mem_univ _)).elim, if_pos rfl]
    · rw [hr0 i (not_lt.1 hi), Finset.sum_eq_zero fun j _ => if_neg fun h => hi (h.trans_lt j.2)]
  have hv : (fun j : Fin n => r.coeff j) = 0 := by
    refine eq_zero_of_mulVec_eq_zero h (funext fun k => ?_)
    have hk : L (r * X ^ (k : ℕ)) = 0 := by
      rw [hr, sub_mul, smul_mul_assoc, smul_mul_assoc, map_sub, map_smul, map_smul, hL k k.2, hP,
        apply_orthogonalPolynomial_mul L ((degree_X_pow_le _).trans_lt (by exact_mod_cast k.2)),
        smul_zero, smul_zero, sub_zero]
    rw [hsum, Finset.sum_mul, map_sum] at hk
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hk
    rw [mul_assoc, ← smul_eq_C_mul, map_smul, ← pow_add, add_comm (j : ℕ), smul_eq_mul, mul_comm]
    rfl
  rw [hsum]
  exact Finset.sum_eq_zero fun j _ => by rw [congrFun hv j, Pi.zero_apply, C_0, zero_mul]

/-- The polynomial of degree two. -/
theorem orthogonalPolynomial_two (m : ℕ → R) :
    orthogonalPolynomial m 2 = C (m 0 * m 2 - m 1 ^ 2) * X ^ 2 - C (m 0 * m 3 - m 1 * m 2) * X +
      C (m 1 * m 3 - m 2 ^ 2) := by
  have h : orthogonalPolynomial m 2 =
      !![C (m 0), C (m 1), C (m 2); C (m 1), C (m 2), C (m 3); 1, X, X ^ 2].det := by
    rw [orthogonalPolynomial]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hankelMatrix, updateRow_apply]
  rw [h, det_fin_three]
  simp
  ring

/-- For the measure with atoms of mass `1` at `0` and `1` the polynomial of degree two vanishes at
the atoms. -/
theorem orthogonalPolynomial_atoms :
    orthogonalPolynomial (fun k => (0 : ℤ) ^ k + 1) 2 = X * (X - 1) := by
  rw [orthogonalPolynomial_two]
  simp
  ring

/-- The Lebesgue measure of the interval `[-1, 1]` gives the Legendre polynomial `(3X² - 1) / 2`, up
to a factor. -/
theorem orthogonalPolynomial_legendre :
    orthogonalPolynomial (fun k => ∫ x in (-1 : ℝ)..1, x ^ k) 2 = C (4 / 9) * (3 * X ^ 2 - 1) := by
  rw [orthogonalPolynomial_two]
  refine Polynomial.funext fun t => ?_
  simp only [integral_pow]
  norm_num
  ring

end Published3.OrthogonalPolynomialSanity
