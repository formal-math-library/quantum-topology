/-
The A-polynomial of a knot without the factor of the abelian representations.
-/
import Canon.APolynomial

/-!
# The reduced A-polynomial

The polynomial `Knot.IsAPolynomial K` cuts out all the one-dimensional components of the closure of
the pairs of eigenvalues of the longitude and a meridian.  One of them, the line `l = 1`, comes from
the abelian representations and carries no information.  Many sources divide the factor `l - 1` out
and give the name of A-polynomial to what is left.

## Main definition

* `Published3.IsReducedAPolynomial K A`: `A` is the A-polynomial of `K` without the factor `l - 1`.
-/

open scoped Manifold
open MvPolynomial

namespace Published3

/-- The polynomial `A` in two variables with integer coefficients is the **A-polynomial of the
knot `K` of the 3-sphere without the factor `l - 1`** of the abelian representations: the product
`(l - 1) A` is an A-polynomial of `K` in the sense of `Knot.IsAPolynomial`, with coprime integer
coefficients, without repeated factors and with the union of the one-dimensional components of the
closure of the eigenvalue pairs as its zero set.

See more: le-colored-jones-a-polynomial p.11
Convention: `X 0` is the eigenvalue `l` of the preferred longitude and `X 1` the eigenvalue `m` of the meridian, as in `Knot.IsAPolynomial`; the polynomial is determined up to sign, and it is `1` for the unknot. -/
def IsReducedAPolynomial
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (A : MvPolynomial (Fin 2) ℤ) : Prop :=
  Knot.IsAPolynomial K ((X 0 - 1) * A)

end Published3
