/-
The ring of polynomials in `n` indeterminates, by recursion on `n`.
-/
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# The multivariate polynomial ring, by recursion

* `multivariatePolynomialRing R n`: the ring `R[X_1, …, X_n]` of polynomials over a commutative
  ring `R` in `n` indeterminates, defined by recursion on `n` as `R[X_1, …, X_{n-1}][X_n]`.

`Sanity.lean` gives its indeterminates, its coefficient map and the isomorphism with Mathlib's
`MvPolynomial (Fin n) R` that matches them, and proves that every polynomial is a sum of
monomials with coefficients in `R` in exactly one way.
-/

universe u

/-- The ring `R[X_1, …, X_n]` of polynomials over the commutative ring `R` in the indeterminates
`X_1, …, X_n`, by recursion on `n`: for `n ≥ 1` it is `R[X_1, …, X_{n-1}][X_n]`, the ring of
polynomials in the one indeterminate `X_n` with coefficients in `R[X_1, …, X_{n-1}]`, so that
for `n = 1` it is the polynomial ring `R[X_1]`. It is given as a bundled commutative ring.

Convention: for `n = 0`, where there is no indeterminate, it is `R`.

See more: shoup-computational-intro p.202
See more: shoup-computational-intro p.201
See more: shoup-computational-intro p.202
See more: shoup-computational-intro p.201 -/
noncomputable def multivariatePolynomialRing (R : Type u) [CommRing R] : ℕ → CommRingCat.{u}
  | 0 => CommRingCat.of R
  | n + 1 => CommRingCat.of (Polynomial (multivariatePolynomialRing R n))
