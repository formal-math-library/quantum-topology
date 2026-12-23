/-
The curve of the non-abelian characters of a double twist knot.
-/
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The character curve of a double twist knot

The double twist knot `J(k, l)` has two bands, one of `k` and one of `l` half twists.  The traces of
the two loops around the bands, under the non-abelian representations of the group of the knot in
`SL₂`, satisfy one equation in Chebyshev polynomials.

## Main definition

* `Published3.doubleTwistCurve k l`: the polynomial of this equation.
-/

namespace Published3

open Polynomial
open scoped Polynomial.Bivariate

/-- The polynomial that belongs to the place `j` of a band of `k` half twists: the Chebyshev
polynomial `f_j`, with `f_0 = 0`, `f_1 = 1` and `f_{j + 1} = x f_j - f_{j - 1}`, for an odd number
of half twists, and the difference `f_j - f_{j - 1}` for an even number. -/
noncomputable def twistPolynomial (k j : ℤ) : ℤ[X] :=
  if Even k then Chebyshev.S ℤ (j - 1) - Chebyshev.S ℤ (j - 2) else Chebyshev.S ℤ (j - 1)

/-- The defining polynomial of the **character curve `D(k, l)` of the double twist knot `J(k, l)`**.
With `m = ⌊k / 2⌋` and `n = ⌊l / 2⌋` it is `h_{m + 1}(r) h_n(t) - h_m(r) h_{n + 1}(t)`, where the
polynomials `h` in `r` are those of a band of `k` half twists and the ones in `t` are those of a
band of `l` half twists.  The inner variable `r` and the outer variable `t` stand for the traces of
the loops around the two bands.

See more: Macasieb–Petersen–van Luijk, On character varieties of two-bridge knot groups, the curve D(k, l)
Convention: the polynomial is written down for all integers `k` and `l`; `J(k, l)` is a knot, with this curve, when `k` or `l` is even. -/
noncomputable def doubleTwistCurve (k l : ℤ) : ℤ[X][Y] :=
  C (twistPolynomial k (k / 2 + 1)) * (twistPolynomial l (l / 2)).map C -
    C (twistPolynomial k (k / 2)) * (twistPolynomial l (l / 2 + 1)).map C

end Published3
