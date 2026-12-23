import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Data.Rat.Defs

/-!
# The Euler number of a two-dimensional orbifold

A two-dimensional orbifold is a surface with finitely many elliptic points, at which it is the
quotient of a disc by a rotation group, and with mirror lines on its boundary, which meet in corner
reflectors.

## Main definitions

* `Published2.Orbifold.eulerNumber χ corners elliptic`: the Euler number.
-/

namespace Published2.Orbifold

/-- The **Euler number of a two-dimensional orbifold** whose underlying surface has the Euler
characteristic `χ`, with corner reflectors of the orders `n_i` and elliptic points of the orders
`m_j`: the number `χ - 1/2 ∑ (1 - 1/n_i) - ∑ (1 - 1/m_j)`.

See more: thurston-gt3m-notes p.329
Convention: the orbifold enters by the Euler characteristic of its underlying surface and by its orders, as in the general formula of the source. The two families of orders are multisets; an order `0` stands for a corner or a point at infinity, whose order is infinite. -/
def eulerNumber (χ : ℤ) (corners elliptic : Multiset ℕ) : ℚ :=
  χ - 1 / 2 * (corners.map fun n : ℕ => 1 - 1 / (n : ℚ)).sum -
    (elliptic.map fun m : ℕ => 1 - 1 / (m : ℚ)).sum

end Published2.Orbifold
