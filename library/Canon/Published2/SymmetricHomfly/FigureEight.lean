/-
The symmetrically coloured HOMFLY-PT polynomials of the figure-eight knot and its mirror curve.
-/
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.Algebra.Polynomial.Basic

/-!
# The figure-eight knot: symmetrically coloured HOMFLY-PT polynomials

## Main definitions

* `Published2.SymmetricHomfly.figureEightValue a q r`: the reduced HOMFLY-PT polynomial of the
  figure-eight knot coloured by the `r`-th symmetric power, as a finite sum.
* `Published2.SymmetricHomfly.figureEightCurve Q`: the mirror curve of the figure-eight knot, its
  Q-deformed A-polynomial.
-/

namespace Published2.SymmetricHomfly

open Polynomial

variable {R : Type*} [CommRing R]

/-- The **reduced HOMFLY-PT polynomial of the figure-eight knot coloured by the `r`-th symmetric
power** of the vector representation, at units `a` and `q` of a commutative ring: the sum over
`0 ≤ k ≤ r` of `a ^ (2 k) q ^ (2 (k² - k)) (a⁻² q²; q⁻²)_k (a⁻² q ^ (-2 r); q⁻²)_k` times the
`q²`-binomial coefficient of `r` and `k`.

See more: krss-knots-quivers-correspondence p.28 ; krss-knots-quivers-correspondence p.17
Convention: the formula of the source for the twist knot with the parameter `p = -1`; `1` for `r = 0`. -/
def figureEightValue (a q : Rˣ) (r : ℕ) : R :=
  ∑ k ∈ Finset.range (r + 1), qBinomial (q ^ 2) r k *
    ((a ^ (2 * k) * q ^ (2 * (k ^ 2 - k)) : Rˣ) : R) *
    Ring.qPochhammer ((a ^ (-2 : ℤ) * q ^ 2 : Rˣ) : R) ((q ^ (-2 : ℤ) : Rˣ) : R) k *
    Ring.qPochhammer ((a ^ (-2 : ℤ) * q ^ (-2 * r : ℤ) : Rˣ) : R) ((q ^ (-2 : ℤ) : Rˣ) : R) k

/-- The **mirror curve of the figure-eight knot**, its Q-deformed A-polynomial, at an element `Q` of
a commutative ring: `(β² - Q β³) + (-1 + 2 β - 2 Q² β⁴ + Q² β⁵) α +
(1 - 2 Q β + 2 Q² β⁴ - Q³ β⁵) α² + (-Q² β² + Q² β³) α³`, with `α` the outer variable and `β` the
inner one.

See more: aganagic-vafa-large-n-duality p.14 -/
noncomputable def figureEightCurve (Q : R) : R[X][X] :=
  let Q := C Q
  let β : R[X] := X
  C (β ^ 2 - Q * β ^ 3) +
  C (-1 + 2 * β - 2 * Q ^ 2 * β ^ 4 + Q ^ 2 * β ^ 5) * X +
  C (1 - 2 * Q * β + 2 * Q ^ 2 * β ^ 4 - Q ^ 3 * β ^ 5) * X ^ 2 +
  C (-Q ^ 2 * β ^ 2 + Q ^ 2 * β ^ 3) * X ^ 3

end Published2.SymmetricHomfly
