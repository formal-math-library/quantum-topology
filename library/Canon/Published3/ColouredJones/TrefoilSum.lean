/-
The closed formula for the coloured Jones polynomials of the left-handed trefoil.
-/
import Canon.Algebra.BigOperators.QPochhammerSymbol
import Mathlib.Algebra.Group.Units.Defs

/-!
# The cyclotomic formula for the trefoil

The coloured Jones polynomials of the left-handed trefoil are given by one finite sum, the
cyclotomic expansion of Habiro and Le.

## Main definitions

* `Published3.leftTrefoilSum q n`: the sum for the colour `n`, at the value `q` of the variable.
-/

namespace Published3

/-- The **cyclotomic formula for the left-handed trefoil**: the sum over `m` of
`q ^ m (q ^ (n + 1); q)_m (q ^ (1 - n); q)_m`, where
`(x; q)_m = (1 - x) (1 - x q) ⋯ (1 - x q ^ (m - 1))`. It is the coloured Jones polynomial of the
left-handed trefoil with framing `0` for the `n`-dimensional representation, `n ≥ 1`, with the value
`1` on the unknot.  The terms with `m ≥ n` vanish, so the sum runs over `m < n`.

See more: gukov-manolescu-two-variable-series p.13
See more: garoufalidis-characteristic-deformation p.9
Convention: `q` is any unit of a commutative ring, in the sources the variable of the Laurent polynomials; the sum over all `m ≥ 0` is cut off at `m = n`, as the remaining terms are zero for `n ≥ 1`. -/
def leftTrefoilSum {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) : R :=
  ∑ m ∈ Finset.range n, (q : R) ^ m * Ring.qPochhammer ((q ^ (n + 1) : Rˣ) : R) q m *
    Ring.qPochhammer ((q ^ (1 - n : ℤ) : Rˣ) : R) q m

end Published3
