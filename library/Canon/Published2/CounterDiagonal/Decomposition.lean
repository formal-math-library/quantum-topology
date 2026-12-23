/-
Generic matrices and the unipotent matrix that makes them counter-triangular.
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The counter-diagonal form of a generic matrix

A square matrix `A` whose minors in the lower left corner do not vanish can be multiplied by upper
triangular matrices with ones on the diagonal, from the left and from the right, so that only the
entries on the counter-diagonal remain: `x⁻¹ * A * y` has this form for exactly one such `x` and
one such `y`. If `A = g⁻¹ * h`, the columns of `g * x` form a basis adapted both to the flag of the
leading columns of `g` and to that of `h`.

## Main definitions

* `Published2.CounterDiagonal.IsCounterDiagonal A`: only entries on the counter-diagonal.
* `Published2.CounterDiagonal.IsGeneric A`: the minors in the lower left corner are not zero.
* `Published2.CounterDiagonal.leftFactor A`: the matrix `x` for a generic matrix `A`.
-/

namespace Published2.CounterDiagonal

variable {n : ℕ}

/-- A square matrix is **counter-diagonal** if it has entries other than `0` only on the diagonal
from the lower left to the upper right corner.

See more: gtz-complex-volume-sl p.29
Convention: entries on the counter-diagonal may vanish; they lie in any ring. -/
def IsCounterDiagonal {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ i j, j ≠ i.rev → A i j = 0

variable {K : Type*} [Field K]

/-- A square matrix of size `n` is **generic** if its minors in the lower left corner are not
zero: for every `j < n` the one with the rows `j, …, n - 1` and the first `n - j` columns.

See more: gtz-complex-volume-sl p.29
Convention: rows and columns are counted from 0; for j = 0 the condition says that the determinant is not zero. -/
def IsGeneric (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ j : Fin n, (A.submatrix (fun r : Fin (n - j) => ⟨j + r, by omega⟩)
    (Fin.castLE (n.sub_le j))).det ≠ 0

/-- The **left unipotent factor** `x` of a generic matrix `A`: the upper triangular matrix with
ones on the diagonal for which `x⁻¹ * A * y` is counter-diagonal, with another such matrix `y`. Its
entry at `(i, j)` is the quotient of two minors of `A` with the first `n - j` columns: the one with
the rows `i, j + 1, …, n - 1`, in this order, by the one with the rows `j, j + 1, …, n - 1`.

See more: gtz-complex-volume-sl p.29
See more: gtz-complex-volume-sl p.30
Convention: rows and columns are counted from 0; for a matrix that is not generic a quotient by 0 is 0. -/
def leftFactor (A : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    (A.submatrix (fun r : Fin (n - j) => if (r : ℕ) = 0 then i else ⟨j + r, by omega⟩)
      (Fin.castLE (n.sub_le j))).det /
    (A.submatrix (fun r : Fin (n - j) => ⟨j + r, by omega⟩) (Fin.castLE (n.sub_le j))).det

end Published2.CounterDiagonal
