/-
Symmetric functions in finitely many variables and the exponents of alternants.
-/
import Canon.SymmetricFunction.Ring

/-!
# Symmetric functions in finitely many variables

A symmetric function in infinitely many variables becomes a symmetric polynomial in `n` variables
when all other variables are set to zero. For a Schur function `s_λ` this polynomial is the quotient
of two alternants, the determinants of the powers of the variables with the exponents `λ + δ` and
`δ`, where `δ = (n - 1, n - 2, …, 0)`.

## Main definitions

* `Published3.toVariables R n`: the map from symmetric functions to polynomials in `n` variables.
* `Published3.addStaircase b`: the sequence `b + δ`.
-/

noncomputable section

namespace Published3

/-- The homomorphism `Λ → R[x₁, …, x_n]` that gives the symmetric polynomial in `n` variables which
a symmetric function becomes when all other variables are set to zero. A complete function goes to
the complete homogeneous symmetric polynomial of the same degree.

See more: lukac-idempotents-hecke-algebra p.2
Convention: symmetric functions are polynomials in the complete functions, as for `SymmetricFunction.complete`; the coefficients lie in any commutative ring `R`, and the variables are numbered from 0. -/
def toVariables (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial ℕ R →ₐ[R] MvPolynomial (Fin n) R :=
  (SymmetricFunctionRing.proj n).comp (SymmetricFunctionRing.ofComplete R)

/-- The exponents `b + δ` of an alternant in `n` variables, for a sequence `b` with `n` terms and
the staircase `δ = (n - 1, n - 2, …, 1, 0)`. For a partition `b` they are strictly decreasing.

See more: lukac-idempotents-hecke-algebra p.2
Convention: the terms are numbered from 0, so that the term `i` is `b i + (n - 1 - i)`; the sequence `b` need not be a partition. -/
def addStaircase {n : ℕ} (b : Fin n → ℕ) (i : Fin n) : ℕ :=
  b i + (n - 1 - i)

end Published3
