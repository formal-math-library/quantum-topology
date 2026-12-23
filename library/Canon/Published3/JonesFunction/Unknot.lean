import Mathlib.Algebra.Polynomial.Basic

/-!
# The recurrence polynomial of the unknot

## Main definitions

* `Published3.JonesFunction.unknotRecurrence t`: the recurrence polynomial of the unknot.
-/

open Polynomial

namespace Published3.JonesFunction

variable {R : Type*} [CommRing R]

/-- The recurrence polynomial of the unknot, `t² (M² - 1) L - (t⁴ M² - 1)`, as a polynomial in `L`,
the outer variable, with coefficients polynomials in `M`. For the operators
`(M f)(n) = t^{2n} f(n)` and `(L f)(n) = f(n + 1)`, with the coefficients on the left, it
annihilates the coloured Jones function of the unknot, `n ↦ [n] = (t^{2n} - t^{-2n}) / (t² - t⁻²)`.
Over a domain, no nonzero operator of lower degree in `L` does so unless `t` is a root of unity.

See more: le-colored-jones-a-polynomial p.3; le-colored-jones-a-polynomial p.6 -/
noncomputable def unknotRecurrence (t : Rˣ) : R[X][X] :=
  C (C ((t : R) ^ 2) * (X ^ 2 - 1)) * X - C (C ((t : R) ^ 4) * X ^ 2 - 1)

end Published3.JonesFunction
