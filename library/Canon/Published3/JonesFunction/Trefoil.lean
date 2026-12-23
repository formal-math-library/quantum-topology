import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Polynomial.Basic

/-!
# The coloured Jones function of the right-handed trefoil and its recurrence

## Main definitions

* `Published3.JonesFunction.trefoil t`: the coloured Jones function of the right-handed trefoil.
* `Published3.JonesFunction.trefoilRecurrence t`: its recurrence polynomial, a polynomial in `L` of
  degree `2` with coefficients polynomials in `M`.
-/

open Polynomial

namespace Published3.JonesFunction

variable {R : Type*} [CommRing R]

/-- The coloured Jones function of the right-handed trefoil with framing `0`. For `n ≥ 1` its
value is `t^{2-2n} / (1 - t⁻⁴) ∑_{k < n} t^{-4kn} (1 - t^{-4n}) (1 - t^{4-4n}) ⋯ (1 - t^{4k-4n})`,
the invariant of the knot coloured by the `n`-dimensional irreducible representation of `sl₂`, with
the value `[n] = (t^{2n} - t^{-2n}) / (t² - t⁻²)` on the unknot. The quotient
`(1 - t^{-4n}) / (1 - t⁻⁴)` is written as `t^{2-2n} [n]`, so that `t` may be any unit of a
commutative ring. It is extended to all integers by `J(0) = 0` and `J(-n) = -J(n)`.

See more: garoufalidis-le-q-holonomic p.2; le-colored-jones-a-polynomial p.6
Convention: `t` is `q^{1/4}` for the variable `q` of the first source. -/
def trefoil (t : Rˣ) (n : ℤ) : R :=
  ((t ^ (4 - 4 * |n|) : Rˣ) : R) * QuantumGroup.qInt (t ^ 2) n *
    ∑ k ∈ Finset.range n.natAbs, ((t ^ (-(4 * k * |n|)) : Rˣ) : R) *
      ∏ i ∈ Finset.range k, (1 - ((t ^ (4 * ((i : ℤ) + 1) - 4 * |n|) : Rˣ) : R))

/-- The recurrence polynomial of the right-handed trefoil,
`(t⁴M¹⁰ - M⁶) L² - (t²M¹⁰ + t⁻¹⁸ - t⁻¹⁰M⁶ - t⁻¹⁴M⁴) L + (t⁻¹⁶ - t⁻⁴M⁴)`, as a polynomial in `L`,
the outer variable, with coefficients polynomials in `M`. For the operators
`(M f)(n) = t^{2n} f(n)` and `(L f)(n) = f(n + 1)`, with the coefficients on the left, it
annihilates the coloured Jones function of the knot.

See more: le-colored-jones-a-polynomial p.2; le-colored-jones-a-polynomial p.3 -/
noncomputable def trefoilRecurrence (t : Rˣ) : R[X][X] :=
  C (C ((t ^ (4 : ℤ) : Rˣ) : R) * X ^ 10 - X ^ 6) * X ^ 2 -
    C (C ((t ^ (2 : ℤ) : Rˣ) : R) * X ^ 10 + C ((t ^ (-18 : ℤ) : Rˣ) : R) -
      C ((t ^ (-10 : ℤ) : Rˣ) : R) * X ^ 6 - C ((t ^ (-14 : ℤ) : Rˣ) : R) * X ^ 4) * X +
    C (C ((t ^ (-16 : ℤ) : Rˣ) : R) - C ((t ^ (-4 : ℤ) : Rˣ) : R) * X ^ 4)

end Published3.JonesFunction
