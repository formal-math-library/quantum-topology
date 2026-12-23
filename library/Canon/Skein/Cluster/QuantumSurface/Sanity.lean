import Canon.Skein.Cluster.QuantumSurface
import Canon.Cluster.ExchangeMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for exchange matrices of skew-symmetric type
-/

namespace QuantumSurfaceSanity

open Matrix

section ExchangeMatrix

/-- `πB = [[0, 1], [−1, 0]]` with an arbitrary row `(5, −7)` is an exchange matrix.
Catalogue: qt-def-exchange-matrix-2. -/
theorem isExchangeMatrix_example :
    (fromRows !![0, 1; -1, 0] !![5, -7] : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℤ).IsExchangeMatrix := by
  rw [IsExchangeMatrix, toRows₁_fromRows]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- A principal part with nonzero diagonal entry, `πB = [1]`, is not skew-symmetric.
Catalogue: qt-def-exchange-matrix-2. -/
theorem not_isExchangeMatrix_diag :
    ¬(Matrix.of fun _ _ => 1 : Matrix (Fin 1 ⊕ Fin 0) (Fin 1) ℤ).IsExchangeMatrix := by
  intro h
  have := congrFun (congrFun h 0) 0
  norm_num [toRows₁_apply] at this

/-- Entry by entry: `B` is an exchange matrix exactly when `b_{ji} = -b_{ij}` for all `i, j ∈ ex`;
nothing is asked of the rows outside `ex`. -/
theorem isExchangeMatrix_iff_apply {ex fr : Type*} (B : Matrix (ex ⊕ fr) ex ℤ) :
    B.IsExchangeMatrix ↔ ∀ i j : ex, B (Sum.inl j) i = -B (Sum.inl i) j := by
  rw [IsExchangeMatrix, ← Matrix.ext_iff]
  exact Iff.rfl

/-- The diagonal of the principal part of an exchange matrix vanishes: `b_{ii} = 0` for
`i ∈ ex`. -/
theorem isExchangeMatrix_apply_inl_self {ex fr : Type*} {B : Matrix (ex ⊕ fr) ex ℤ}
    (h : B.IsExchangeMatrix) (i : ex) : B (Sum.inl i) i = 0 := by
  have := (isExchangeMatrix_iff_apply B).1 h i i
  omega

/-- The zero matrix is an exchange matrix. -/
theorem isExchangeMatrix_zero {ex fr : Type*} : (0 : Matrix (ex ⊕ fr) ex ℤ).IsExchangeMatrix :=
  (isExchangeMatrix_iff_apply 0).2 fun _ _ => neg_zero.symm

/-- The opposite of an exchange matrix is an exchange matrix. -/
theorem isExchangeMatrix_neg {ex fr : Type*} {B : Matrix (ex ⊕ fr) ex ℤ}
    (h : B.IsExchangeMatrix) : (-B).IsExchangeMatrix := by
  rw [isExchangeMatrix_iff_apply] at h ⊢
  intro i j
  rw [Matrix.neg_apply, Matrix.neg_apply, h i j]

/-- The sum of two exchange matrices for the same `ex ⊆ [1, N]` is an exchange matrix. -/
theorem isExchangeMatrix_add {ex fr : Type*} {B B' : Matrix (ex ⊕ fr) ex ℤ}
    (h : B.IsExchangeMatrix) (h' : B'.IsExchangeMatrix) : (B + B').IsExchangeMatrix := by
  rw [isExchangeMatrix_iff_apply] at h h' ⊢
  intro i j
  rw [Matrix.add_apply, Matrix.add_apply, h i j, h' i j, neg_add]

/-- The integer multiples of an exchange matrix are exchange matrices. -/
theorem isExchangeMatrix_zsmul {ex fr : Type*} {B : Matrix (ex ⊕ fr) ex ℤ} (n : ℤ)
    (h : B.IsExchangeMatrix) : (n • B).IsExchangeMatrix := by
  rw [isExchangeMatrix_iff_apply] at h ⊢
  intro i j
  rw [Matrix.smul_apply, Matrix.smul_apply, h i j, smul_neg]

/-- The rows outside `ex` are free: the matrix with the rows `P` in `ex` and the rows `F` outside
is an exchange matrix exactly when `P` is skew-symmetric, whatever `F` is. -/
theorem isExchangeMatrix_fromRows_iff {ex fr : Type*} (P : Matrix ex ex ℤ) (F : Matrix fr ex ℤ) :
    (fromRows P F).IsExchangeMatrix ↔ Pᵀ = -P := by
  rw [IsExchangeMatrix, toRows₁_fromRows]

/-- For `ex = ∅` every matrix, which has no column, is an exchange matrix. -/
theorem isExchangeMatrix_of_isEmpty {ex fr : Type*} [IsEmpty ex] (B : Matrix (ex ⊕ fr) ex ℤ) :
    B.IsExchangeMatrix :=
  (isExchangeMatrix_iff_apply B).2 fun i => isEmptyElim i

/-- A symmetric principal part, `πB = [[0, 1], [1, 0]]`, is not skew-symmetric although its
diagonal vanishes: the matrix with this part and the row `(5, −7)` is no exchange matrix. -/
theorem not_isExchangeMatrix_symm :
    ¬(fromRows !![0, 1; 1, 0] !![5, -7] : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℤ).IsExchangeMatrix := by
  rw [isExchangeMatrix_fromRows_iff]
  intro h
  have := congrFun (congrFun h 0) 1
  revert this
  decide

/-- A principal part that is skew-symmetrizable without being skew-symmetric,
`πB = [[0, 1], [−2, 0]]` (the type `B₂`), gives no exchange matrix of skew-symmetric type, whatever
the rows outside `ex` are. -/
theorem not_isExchangeMatrix_skewSymmetrizable (F : Matrix (Fin 1) (Fin 2) ℤ) :
    ¬(fromRows !![0, 1; -2, 0] F).IsExchangeMatrix := by
  rw [isExchangeMatrix_fromRows_iff]
  intro h
  have := congrFun (congrFun h 0) 1
  revert this
  decide

/-- The bracket `|p| q + p |q|` of the mutation rule is even. -/
theorem two_dvd_abs_mul_add_mul_abs (p q : ℤ) : (2 : ℤ) ∣ |p| * q + p * |q| := by
  rcases abs_choice p with hp | hp <;> rcases abs_choice q with hq | hq <;> rw [hp, hq]
  · exact ⟨p * q, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨0, by ring⟩
  · exact ⟨-(p * q), by ring⟩

/-- Mutation keeps exchange matrices: the mutation `μ_k(B)` of an exchange matrix at any
`k ∈ ex`, by the rule of `Cluster.matrixMutation` with each column read as the row of the same
index, is again an exchange matrix for the same `ex`. -/
theorem isExchangeMatrix_matrixMutation {ex fr : Type*} [DecidableEq ex] [DecidableEq fr]
    {B : Matrix (ex ⊕ fr) ex ℤ} (h : B.IsExchangeMatrix) (k : ex) :
    (Cluster.matrixMutation Sum.inl B k).IsExchangeMatrix := by
  rw [isExchangeMatrix_iff_apply] at h ⊢
  intro i j
  simp only [Cluster.matrixMutation, Matrix.of_apply, Sum.inl.injEq]
  by_cases hj : j = k
  · rw [if_pos (Or.inl hj), if_pos (Or.inr hj), h i j]
  · by_cases hi : i = k
    · rw [if_pos (Or.inr hi), if_pos (Or.inl hi), h i j]
    · rw [if_neg (not_or.2 ⟨hj, hi⟩), if_neg (not_or.2 ⟨hi, hj⟩), h i j, h k j, h i k, abs_neg,
        abs_neg, neg_add, ← Int.neg_ediv_of_dvd (two_dvd_abs_mul_add_mul_abs _ _)]
      congr 2
      ring

/-- A mutation computed. At the first index of `ex`, the exchange matrix of
`isExchangeMatrix_example`, with principal part `[[0, 1], [−1, 0]]` and the row `(5, −7)` outside
`ex`, becomes the matrix with principal part `[[0, −1], [1, 0]]` and the row `(−5, −2)`: the row
outside `ex` changes with the others, and the result is an exchange matrix. -/
theorem matrixMutation_isExchangeMatrix_example :
    Cluster.matrixMutation Sum.inl
        (fromRows !![0, 1; -1, 0] !![5, -7] : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℤ) 0 =
      fromRows !![0, -1; 1, 0] !![-5, -2] ∧
    (fromRows !![0, -1; 1, 0] !![-5, -2] : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℤ).IsExchangeMatrix := by
  have h : Cluster.matrixMutation Sum.inl
      (fromRows !![0, 1; -1, 0] !![5, -7] : Matrix (Fin 2 ⊕ Fin 1) (Fin 2) ℤ) 0 =
      fromRows !![0, -1; 1, 0] !![-5, -2] := by
    ext i j
    rcases i with i | i <;> fin_cases i <;> fin_cases j <;> decide
  exact ⟨h, h ▸ isExchangeMatrix_matrixMutation isExchangeMatrix_example 0⟩

end ExchangeMatrix

end QuantumSurfaceSanity
