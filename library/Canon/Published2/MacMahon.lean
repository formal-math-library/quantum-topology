/-
The coefficients of MacMahon's master theorem.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The coefficients of MacMahon's master theorem

MacMahon's master theorem computes the generating function of certain coefficients of products of
linear forms: for a square matrix `A` it is the inverse of the determinant of `1 - X A`, where `X`
is the diagonal matrix of the variables.

## Main definitions

* `Published2.MacMahon.coefficient A e`: the coefficient for the matrix `A` and the exponents `e`.
-/

noncomputable section

namespace Published2.MacMahon

variable {n R : Type*} [Fintype n] [CommSemiring R]

/-- The coefficient of MacMahon's master theorem for a square matrix `A` and a vector `e` of
exponents.  The row `i` of `A` gives a linear form in variables indexed by the columns; this is
raised to the power `e i`, and the coefficient of the monomial with exponents `e` is taken in the
product over all rows.

See more: standard textbooks -/
def coefficient (A : Matrix n n R) (e : n →₀ ℕ) : R :=
  (∏ i, (∑ j, MvPolynomial.C (A i j) * MvPolynomial.X j) ^ e i).coeff e

end Published2.MacMahon
