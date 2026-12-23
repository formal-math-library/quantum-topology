import Canon.Knot.JonesPolynomial
import Canon.RingTheory.PowerSeries.ExpExpansion
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The modified coefficients of the Jones polynomial

The Jones polynomial `J_K(q)` of a knot becomes a power series in `t` when `q` is replaced by
`e^t`. The coefficients `j_n(K)` of this series are the modified coefficients of the Jones
polynomial; they appear in the first terms of the Kontsevich integral of a knot.

## Main definitions

* `Vassiliev.modifiedJonesCoeff K n`: the coefficient `j_n(K)` of `tⁿ` in `J_K(e^t)`, for the
  Jones polynomial `Knot.Link.jonesPolynomial` of the knot, which is read off a diagram.

The tests show that these are the numbers `Vassiliev.jonesCoeff`, which are defined through the
coloured Jones polynomial of a braid word.
-/

open scoped Manifold

namespace Vassiliev

/-- The modified coefficient `j_n(K)` of the Jones polynomial of a knot `K` in `ℝ³`: the
coefficient of `tⁿ` in the formal power series `J_K(e^t)` that the Jones polynomial `J_K(q)` of
`K` becomes when `e^t` is put for `q`, so that `J_K(e^t) = ∑ₙ j_n(K) tⁿ`.

The Jones polynomial `Knot.Link.jonesPolynomial` of `K` has integer coefficients and its variable
is `q^{1/2}`, which takes the value `e^{t/2}`: a term `a q^{k/2}` contributes `a (k/2)ⁿ / n!` to
`j_n(K)`, a rational number.

See more: chmutov-duzhin-kontsevich-integral p.11
See more: cdm-vassiliev-book p.84
See more: chmutov-duzhin-kontsevich-integral p.11
Convention: `K` is a smooth parametrized knot in `ℝ³`; `q` is the variable `t` of the Jones polynomial with value `1` on the unknot and `q + q³ - q⁴` on the right-handed trefoil, and the variable of `Knot.Link.jonesPolynomial` is `q^{1/2}`. -/
noncomputable def modifiedJonesCoeff
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) (n : ℕ) : ℚ :=
  PowerSeries.coeff n (LaurentPolynomial.expExpansion (1 / 2) K.jonesPolynomial)

end Vassiliev
