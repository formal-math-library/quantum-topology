/-
The Hasse derivatives of polynomials in several variables.
-/
import Mathlib.RingTheory.MvPolynomial.Basic

/-!
# Hasse derivatives in several variables

The Hasse derivative `D_i` of multi-index `i` of a polynomial `f` in several variables is the
coefficient of `Z ^ i` in the Taylor expansion of `f (X + Z)`.  Over the rational numbers it is the
mixed partial derivative of multi-index `i` divided by the product of the factorials `i_h !`; it
has integer coefficients and makes sense over every ring.

* `Published.Polynomial.mvHasseDeriv i`: the Hasse derivative of multi-index `i`.

For one variable it is `Polynomial.hasseDeriv`.
-/

namespace Published.Polynomial

open MvPolynomial

/-- The *Hasse derivative* of multi-index `i` of polynomials in several variables: the linear map
that sends the monomial `X ^ j` to `(∏ h, (j_h choose i_h)) X ^ (j - i)`, which is `0` unless
`i_h ≤ j_h` for every variable `X_h`.

See more: standard textbooks -/
noncomputable def mvHasseDeriv {σ R : Type*} [CommSemiring R] (i : σ →₀ ℕ) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun j =>
    monomial (j - i) ((i.prod fun h n => (j h).choose n : ℕ) : R)

end Published.Polynomial
