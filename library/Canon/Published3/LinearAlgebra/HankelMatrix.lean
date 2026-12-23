/-
Hankel and Toeplitz matrices.
-/
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Hankel and Toeplitz matrices

The entries of a Hankel matrix depend on the sum of the two indices only, those of a Toeplitz matrix
on their difference only.

## Main definitions

* `Published3.hankelMatrix a m n`: the Hankel matrix of a sequence.
* `Published3.toeplitzMatrix a m n`: the Toeplitz matrix of a family over the integers.
-/

namespace Published3

variable {R : Type*}

/-- The **Hankel matrix** with `m` rows and `n` columns of the sequence `a`: the entry in the row
`i` and the column `j` is `a (i + j)`.

See more: standard notion (Gillard–Usevich, Hankel low-rank approximation and completion in time series
analysis and forecasting: a brief review, arXiv:2206.05103, Section 2.1, equation (2); Van Assche,
Orthogonal and multiple orthogonal polynomials, random matrices, and Painlevé equations,
arXiv:1904.07518)
Convention: rows and columns are counted from zero, and the matrix need not be square. The matrix that begins with the index `o` is the one of the sequence `k ↦ a (o + k)`. -/
def hankelMatrix (a : ℕ → R) (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => a (i + j)

/-- The **Toeplitz matrix** with `m` rows and `n` columns of the family `a`: the entry in the row
`i` and the column `j` is `a (i - j)`.  It is lower triangular when `a` vanishes at the negative
integers, as the family of the coefficients of a polynomial does.

Original citation: Heinig, Rost, Algebraic Methods for Toeplitz-like Matrices and Operators.
See more: standard notion (Wikipedia, Toeplitz matrix)
Convention: rows and columns are counted from zero, and the matrix need not be square. -/
def toeplitzMatrix (a : ℤ → R) (m n : ℕ) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => a (i - j)

end Published3
