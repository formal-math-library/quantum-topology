import Canon.ColoredJones.OfLink
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The coefficients `j_n` of the Jones polynomial

After the substitution `t = e^h` the Jones polynomial of a knot becomes a power series in `h`.
Its coefficients `j_n` are the invariants of knots that make the Jones polynomial a power series
Vassiliev invariant.

## Main definitions

* `Vassiliev.jonesCoeff K n`: the coefficient `j_n(K)` of `hⁿ` in the Jones polynomial of the
  knot `K` at `t = e^h`.

The Jones polynomial of a knot is its coloured Jones polynomial for the colour `2`. The tests show
that it is the Jones polynomial of every oriented diagram of the knot, and that `j_n` is a
Vassiliev invariant of order at most `n`.
-/

open scoped Manifold

namespace Vassiliev

/-- The coefficient `j_n(K)` of the Jones polynomial of an oriented knot `K` in `ℝ³`: substitute
`t = e^h` in the Jones polynomial `J(K)`, a Laurent polynomial in `t^{1/4}` with integer
coefficients, and expand it into a formal power series in `h` with rational coefficients; then
`j_n(K)` is the coefficient of `hⁿ`, so that `J(K)|_{t = e^h} = ∑ₙ j_n(K) hⁿ`.

The Jones polynomial of `K` is the coloured Jones polynomial `ColoredJones.ofLink` of `K` for the
colour `2`, a Laurent polynomial in `T = t^{-1/4}`; the substitution `t = e^h` is `T = e^{-h/4}`.

See more: cdm-vassiliev-book p.84
See more: cdm-vassiliev-book p.84
Convention: `K` is a smooth parametrized knot in `ℝ³`, read in the 3-sphere `ℝ³ ∪ {∞}`; the Jones polynomial is `1` on the unknot and `t + t³ - t⁴` on the right-handed trefoil, and the variable `T` of `ColoredJones.ofLink` is the source's `a = t^{-1/4}`. -/
noncomputable def jonesCoeff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) : ℚ :=
  PowerSeries.coeff n
    (LaurentPolynomial.expExpansion (-1 / 4) (ColoredJones.ofLink K.toSphere 2))

end Vassiliev
