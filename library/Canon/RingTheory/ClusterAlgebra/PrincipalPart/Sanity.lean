/-
Tests of the principal part of an exchange matrix.
-/
import Canon.RingTheory.ClusterAlgebra.PrincipalPart
import Canon.Cluster.ExchangeMatrix
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Basic

/-!
# Tests of the principal part of an exchange matrix

* Values: a `3 × 2` exchange matrix of type `B₂` with one frozen row, whose principal part is
  `[[0, 1], [-2, 0]]`; a matrix with exchangeable indices `0` and `2`, where the frozen row lies
  between the two exchangeable rows.
* Skew-symmetrizability, `D B` skew-symmetric for a diagonal matrix `D` with positive entries:
  it holds for the principal part of the first example with `D = diag (2, 1)` and fails for a
  matrix with symmetric principal part.
* Properties: the principal part of the columns of a square matrix is a principal submatrix; a
  frozen row does not enter it; mutation in an exchangeable direction commutes with it.
* Link with `Cluster.principalPart`, the same operation for labels given by a predicate.
-/

namespace PrincipalPartSanity

open Matrix

/-- The columns of a square matrix with a label in `ex`, as a matrix with rows labelled by all
the indices. -/
def columns {m : ℕ} (ex : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℤ) : Matrix (Fin m) ex ℤ :=
  of fun i j => M i j

/-- A `3 × 2` exchange matrix of type `B₂`: exchangeable indices `0` and `1`, frozen row
`(1, -1)` with label `2`. -/
def b2Tilde : Matrix (Fin 3) ({0, 1} : Finset (Fin 3)) ℤ :=
  columns {0, 1} !![0, 1, 0; -2, 0, 0; 1, -1, 0]

/-- A `3 × 2` exchange matrix with exchangeable indices `0` and `2` and frozen row `(5, 7)` with
label `1`. -/
def skewTilde : Matrix (Fin 3) ({0, 2} : Finset (Fin 3)) ℤ :=
  columns {0, 2} !![0, 0, 3; 5, 0, 7; -3, 0, 0]

/-- A `3 × 2` matrix whose rows with labels `0` and `1` form a symmetric matrix. -/
def symTilde : Matrix (Fin 3) ({0, 1} : Finset (Fin 3)) ℤ :=
  columns {0, 1} !![0, 1, 0; 1, 0, 0; 1, -1, 0]

/-- The principal part of `b2Tilde` is `[[0, 1], [-2, 0]]`: the frozen row `(1, -1)` is left
out. -/
theorem principalPart_b2Tilde :
    b2Tilde.principalPart ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 ∧
      b2Tilde.principalPart ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 ∧
      b2Tilde.principalPart ⟨1, by decide⟩ ⟨0, by decide⟩ = -2 ∧
      b2Tilde.principalPart ⟨1, by decide⟩ ⟨1, by decide⟩ = 0 := by
  decide

/-- The principal part of `skewTilde` is `[[0, 3], [-3, 0]]`, made of the rows with labels `0`
and `2`. -/
theorem principalPart_skewTilde :
    skewTilde.principalPart ⟨0, by decide⟩ ⟨0, by decide⟩ = 0 ∧
      skewTilde.principalPart ⟨0, by decide⟩ ⟨2, by decide⟩ = 3 ∧
      skewTilde.principalPart ⟨2, by decide⟩ ⟨0, by decide⟩ = -3 ∧
      skewTilde.principalPart ⟨2, by decide⟩ ⟨2, by decide⟩ = 0 := by
  decide

/-- The principal part of `skewTilde` is skew-symmetric, although `skewTilde` has a frozen row
with positive entries. -/
theorem transpose_principalPart_skewTilde :
    skewTilde.principalPartᵀ = -skewTilde.principalPart := by
  decide

/-- The principal part of `b2Tilde` is skew-symmetrizable: `D B` is skew-symmetric for the
diagonal matrix `D = diag (2, 1)`. -/
theorem exists_diagonal_mul_principalPart_b2Tilde :
    ∃ d : ({0, 1} : Finset (Fin 3)) → ℤ, (∀ i, 0 < d i) ∧
      (diagonal d * b2Tilde.principalPart)ᵀ = -(diagonal d * b2Tilde.principalPart) :=
  ⟨fun i => if (i : Fin 3) = 0 then 2 else 1, by decide, by decide⟩

/-- The principal part of `b2Tilde` is not skew-symmetric. -/
theorem transpose_principalPart_b2Tilde_ne :
    b2Tilde.principalPartᵀ ≠ -b2Tilde.principalPart := by
  decide

/-- The principal part of `symTilde` is not skew-symmetrizable, so `symTilde` is not the exchange
matrix of a seed. -/
theorem not_exists_diagonal_mul_principalPart_symTilde :
    ¬ ∃ d : ({0, 1} : Finset (Fin 3)) → ℤ, (∀ i, 0 < d i) ∧
      (diagonal d * symTilde.principalPart)ᵀ = -(diagonal d * symTilde.principalPart) := by
  rintro ⟨d, hd, h⟩
  have h01 := congrFun (congrFun h ⟨0, by decide⟩) ⟨1, by decide⟩
  have h0 := hd ⟨0, by decide⟩
  have h1 := hd ⟨1, by decide⟩
  simp only [transpose_apply, neg_apply, diagonal_mul] at h01
  have e10 : symTilde.principalPart ⟨1, by decide⟩ ⟨0, by decide⟩ = 1 := by decide
  have e01 : symTilde.principalPart ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 := by decide
  rw [e10, e01] at h01
  omega

/-- The principal part of the columns with labels in `ex` of a square matrix is its principal
submatrix on `ex`. -/
theorem principalPart_columns {m : ℕ} (ex : Finset (Fin m)) (M : Matrix (Fin m) (Fin m) ℤ) :
    (columns ex M).principalPart =
      M.submatrix (fun i : ex => (i : Fin m)) fun j : ex => (j : Fin m) :=
  rfl

/-- A frozen row does not enter the principal part: replacing a row whose label is not in `ex`
does not change it. -/
theorem principalPart_updateRow {ι : Type*} [DecidableEq ι] {ex : Finset ι} (B : Matrix ι ex ℤ)
    {i : ι} (hi : i ∉ ex) (r : ex → ℤ) : (B.updateRow i r).principalPart = B.principalPart := by
  ext j k
  have h : (j : ι) ≠ i := fun h => hi (h ▸ j.2)
  simp [principalPart, updateRow_ne h]

/-- Mutation in an exchangeable direction commutes with taking the principal part. -/
theorem principalPart_matrixMutation {ι : Type*} [DecidableEq ι] {ex : Finset ι}
    (B : Matrix ι ex ℤ) (k : ex) :
    (Cluster.matrixMutation (fun j : ex => (j : ι)) B k).principalPart =
      Cluster.matrixMutation id B.principalPart k := by
  ext i j
  simp only [principalPart, Cluster.matrixMutation, of_apply, id, Subtype.coe_inj]

/-- The principal part is `Cluster.principalPart`, which takes the labels of the columns from a
predicate on the labels of the rows. -/
theorem principalPart_eq_cluster_principalPart {ι : Type*} {ex : Finset ι} (B : Matrix ι ex ℤ) :
    B.principalPart = Cluster.principalPart B :=
  rfl

end PrincipalPartSanity
