/-
Affine hyperelliptic curves in the complex plane of dimension two.
-/
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Data.Complex.Basic

/-!
# Affine hyperelliptic curves

A complex polynomial `f` in one variable defines the plane curve `y² = f(x)`, a double covering of
the line with the coordinate `x` that is branched at the zeros of `f`.  If `f` has no multiple zeros
and its degree is at least five, this is the affine part of a hyperelliptic curve.

## Main definitions

* `Published3.hyperellipticPolynomial f`: the polynomial `y² - f(x)`.
* `Published3.affineHyperellipticCurve f`: the curve `y² = f(x)` in `ℂ²`.
-/

open Polynomial Polynomial.Bivariate

namespace Published3

/-- The polynomial `y² - f(x)` in two variables, the equation of the affine hyperelliptic curve of
the complex polynomial `f`.

Original citation: Poonen (2017), Rational points on varieties, p.126.
See more: Poonen, Lectures on rational points on curves (March 5, 2006 version), Example 2.8.5; Teleman,
Riemann Surfaces
Convention: `Y` is the variable `y`, and the coefficients are polynomials in `x`; the polynomial is defined for every `f`, also for those with multiple zeros or of degree less than five. -/
noncomputable def hyperellipticPolynomial (f : ℂ[X]) : ℂ[X][Y] :=
  Y ^ 2 - C f

/-- The affine hyperelliptic curve `y² = f(x)` of the complex polynomial `f`: the set of the points
`(x, y)` of `ℂ²` at which the polynomial `y² - f(x)` vanishes.

Original citation: Poonen (2017), Rational points on varieties, p.126.
See more: Poonen, Lectures on rational points on curves, Example 2.8.5; Taylor, Notes on Compact Riemann
Surfaces; Teleman, Riemann Surfaces
Convention: the curve is defined for every polynomial `f`; a standard example takes a polynomial of degree six without multiple zeros. -/
def affineHyperellipticCurve (f : ℂ[X]) : Set (ℂ × ℂ) :=
  {p | (hyperellipticPolynomial f).evalEval p.1 p.2 = 0}

end Published3
