import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The Fricke polynomial

Over any commutative ring, the trace of the commutator `A B A⁻¹ B⁻¹` of two `2 × 2` matrices of
determinant one is a polynomial in the traces of `A`, `B` and `A B`. This polynomial was found by
Fricke and Klein. Its value is `2` exactly when the two matrices, over an algebraically closed
field, have a common eigenvector.

## Main definition

* `Published3.frickePolynomial R`: the polynomial, with coefficients in `R`.
-/

namespace Published3

open MvPolynomial

/-- The **Fricke polynomial** `x² + y² + z² - x y z - 2` in three variables, which gives the trace
of the commutator `A B A⁻¹ B⁻¹` of two `2 × 2` matrices of determinant one in terms of `x = tr A`,
`y = tr B` and `z = tr (A B)`.

See more: standard notion (the trace polynomial of the commutator: Fricke and Klein, Vorlesungen über die Theorie der automorphen Functionen I; Goldman, Trace coordinates on Fricke spaces of some simple hyperbolic surfaces) -/
noncomputable def frickePolynomial (R : Type*) [CommRing R] : MvPolynomial (Fin 3) R :=
  X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 - X 0 * X 1 * X 2 - 2

end Published3
