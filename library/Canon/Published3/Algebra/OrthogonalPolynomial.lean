/-
The orthogonal polynomials of a sequence of moments.
-/
import Canon.Published3.LinearAlgebra.HankelMatrix
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Orthogonal polynomials

A measure on the line with the moments `mₖ = ∫ xᵏ dμ` gives the pairing `∫ p q dμ` of polynomials.
For every `n` there is a polynomial of degree `n` orthogonal to all polynomials of smaller degree.
It is unique up to a factor, and it is a determinant of moments and powers of the variable.

## Main definitions

* `Published3.orthogonalPolynomial m n`: the orthogonal polynomial of degree `n`.
-/

open Polynomial

namespace Published3

variable {R : Type*} [CommRing R]

/-- The **orthogonal polynomial** of degree `n` of the moments `m₀, m₁, …`: the determinant of the
matrix with the rows `(mᵢ, mᵢ₊₁, …, mᵢ₊ₙ)` for `i < n` and with the last row `(1, X, …, Xⁿ)`.

See more: standard notion (Van Assche, Orthogonal and multiple orthogonal polynomials, random matrices, and
Painlevé equations, arXiv:1904.07518, §1, eq. (1.4))
Convention: it is not normalised; its leading coefficient is the determinant of the Hankel matrix of `m₀, …, m₂ₙ₋₂`, and the degree is `n` when this number is not zero. -/
noncomputable def orthogonalPolynomial (m : ℕ → R) (n : ℕ) : R[X] :=
  ((hankelMatrix (fun k => C (m k)) (n + 1) (n + 1)).updateRow (Fin.last n)
    fun j => X ^ (j : ℕ)).det

end Published3
