import Canon.Knot.LevineTristram
import Canon.Published3.Knot.LevineTristramMatrix
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Tests for the Levine–Tristram matrix over the Laurent polynomials

At a complex number of modulus one the matrix becomes the Levine–Tristram form of the library. It is
hermitian, it changes by congruence with the Seifert matrix, and its determinant is the Alexander
polynomial times a power of `1 - T`. For a Seifert matrix of the trefoil its entries are computed.
-/

namespace Published3.LevineTristramMatrixSanity

open LaurentPolynomial Matrix

variable {ι : Type*} (V : Matrix ι ι ℤ)

/-- Property. At a complex number `z` of modulus one the matrix is the Levine–Tristram form. -/
theorem map_eval (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1) :
    (levineTristramMatrix V).map (eval₂ (Int.castRingHom ℂ) z) = V.levineTristramForm z := by
  have h : ((z⁻¹ : ℂˣ) : ℂ) = starRingEnd ℂ z := by
    rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj hz]
  ext i j
  simp [levineTristramMatrix, levineTristramForm, h]

/-- Property. The matrix is hermitian for the involution that exchanges `T` and `T⁻¹`. -/
theorem transpose_map_invert :
    (levineTristramMatrix V).transpose.map invert = levineTristramMatrix V := by
  ext1 i j
  simp [levineTristramMatrix, add_comm]

/-- Property. A change of basis of the Seifert surface changes the matrix by congruence. -/
theorem congruence [Fintype ι] (P : Matrix ι ι ℤ) :
    levineTristramMatrix (P * V * P.transpose) =
      P.map C * levineTristramMatrix V * (P.map C).transpose := by
  have h : ∀ A B : Matrix ι ι ℤ, (A * B).map (C : ℤ →+* ℤ[T;T⁻¹]) = A.map C * B.map C :=
    fun A B => Matrix.map_mul
  rw [levineTristramMatrix, levineTristramMatrix, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, h, h, h, h, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.transpose_map, Matrix.mul_assoc,
    Matrix.mul_assoc]

/-- Property. The determinant is a power of `1 - T` times the Alexander polynomial
`det (V - T⁻¹ Vᵀ)`. -/
theorem det_eq [Fintype ι] [DecidableEq ι] :
    (levineTristramMatrix V).det = (1 - T 1) ^ Fintype.card ι *
      (V.map C - (T (-1) : ℤ[T;T⁻¹]) • V.transpose.map C).det := by
  rw [← Matrix.det_smul]
  congr 1
  have h : (T 1 * T (-1) : ℤ[T;T⁻¹]) = 1 := by rw [← T_add]; simp
  rw [levineTristramMatrix, ← neg_sub (T (-1)) 1, neg_smul, ← sub_eq_add_neg, smul_sub, smul_smul,
    sub_mul, one_mul, h]

/-- Value. The matrix of a Seifert matrix of the trefoil. -/
theorem trefoil :
    levineTristramMatrix !![-1, 1; 0, -1] =
      !![T 1 + T (-1) - 2, 1 - T 1; 1 - T (-1), T 1 + T (-1) - 2] := by
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [levineTristramMatrix] <;> ring

end Published3.LevineTristramMatrixSanity
