import Canon.Published3.LinearAlgebra.HankelMatrix
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Circulant
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Tests for Hankel and Toeplitz matrices
-/

namespace Published3.HankelMatrixSanity

open Matrix Polynomial

variable {R : Type*}

/-! ### Hankel matrices -/

/-- Two rows and three columns. -/
theorem hankelMatrix_two_three (a : ℕ → R) :
    hankelMatrix a 2 3 = !![a 0, a 1, a 2; a 1, a 2, a 3] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Square Hankel matrices are symmetric. -/
theorem isSymm_hankelMatrix (a : ℕ → R) (n : ℕ) : (hankelMatrix a n n).IsSymm := by
  ext i j
  simp [hankelMatrix, add_comm]

/-- The Hankel matrix of the power sums of `n` numbers is the product of their Vandermonde matrix
with its transpose, so that its determinant is their discriminant. -/
theorem hankelMatrix_powerSum [CommRing R] {n : ℕ} (v : Fin n → R) :
    hankelMatrix (fun k => ∑ i, v i ^ k) n n = (vandermonde v)ᵀ * vandermonde v := by
  ext i j
  rw [vandermonde_transpose_mul_vandermonde]
  rfl

/-- A linear recurrence for the sequence is a vector in the kernel: the Fibonacci numbers. -/
theorem hankelMatrix_fib (m : ℕ) :
    hankelMatrix (fun k => (Nat.fib k : ℤ)) m 3 *ᵥ ![1, 1, -1] = 0 := by
  ext i
  simp [hankelMatrix, mulVec, dotProduct, Fin.sum_univ_three, Nat.fib_add_two]

/-! ### Toeplitz matrices -/

/-- Two rows and three columns. -/
theorem toeplitzMatrix_two_three (a : ℤ → R) :
    toeplitzMatrix a 2 3 = !![a 0, a (-1), a (-2); a 1, a 0, a (-1)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem coeff_toLaurent_natCast [CommSemiring R] (p : R[X]) (k : ℕ) :
    (toLaurent p).coeff k = p.coeff k := by
  rw [toLaurent_apply]
  exact Finsupp.mapDomain_apply Nat.cast_injective _ k

private theorem coeff_toLaurent_of_neg [CommSemiring R] (p : R[X]) {k : ℤ} (hk : k < 0) :
    (toLaurent p).coeff k = 0 := by
  rw [toLaurent_apply]
  exact Finsupp.mapDomain_of_notMem_range _ k fun ⟨l, hl⟩ => by omega

/-- The coefficients of a polynomial `p`. The Toeplitz matrix is lower triangular, and it is the
multiplication by `p` up to terms of degree `n`. -/
theorem toeplitzMatrix_mulVec_coeff [CommSemiring R] (p q : R[X]) (n : ℕ) :
    toeplitzMatrix (toLaurent p).coeff n n *ᵥ (fun j => q.coeff j) =
      fun i : Fin n => (p * q).coeff i := by
  ext i
  rw [mul_comm p q, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun a b => q.coeff a * p.coeff b]
  refine (Fin.sum_univ_eq_sum_range (fun j => (toLaurent p).coeff (i - j) * q.coeff j) n).trans ?_
  rw [← Finset.sum_subset (Finset.range_subset_range.2 i.2) fun j _ hj => ?_]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [mul_comm, ← Nat.cast_sub (Nat.le_of_lt_succ (Finset.mem_range.1 hj)),
      coeff_toLaurent_natCast]
  · rw [coeff_toLaurent_of_neg, zero_mul]
    simp at hj
    omega

/-- A family with the period `n`. The Toeplitz matrix is the circulant matrix. -/
theorem toeplitzMatrix_eq_circulant (n : ℕ) (v : ZMod (n + 1) → R) :
    toeplitzMatrix (fun k => v k) (n + 1) (n + 1) = circulant v := by
  ext i j
  change v ((i - j : ℤ) : ZMod (n + 1)) = v (i - j)
  rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
  exact congrArg₂ (fun a b => v (a - b)) (ZMod.natCast_zmod_val (n := n + 1) i)
    (ZMod.natCast_zmod_val (n := n + 1) j)

/-- With the columns in the opposite order a Toeplitz matrix is a Hankel matrix. -/
theorem toeplitzMatrix_submatrix_rev (a : ℤ → R) (m n : ℕ) :
    (toeplitzMatrix a m n).submatrix id Fin.rev = hankelMatrix (fun k => a (k + 1 - n)) m n := by
  ext i j
  simp only [toeplitzMatrix, hankelMatrix, submatrix_apply, of_apply, id_eq, Fin.val_rev]
  congr 1
  omega

end Published3.HankelMatrixSanity
