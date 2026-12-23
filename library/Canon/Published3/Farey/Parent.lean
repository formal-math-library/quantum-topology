import Mathlib.Data.Int.Order.Basic

/-!
# Farey parents

A slope is given by a vector `v = (q, a)` of `ℤ²` with coprime coordinates: it is the fraction
`a / q`, or `∞` for `q = 0`.  A fraction that is not an integer has two neighbours in the Farey
diagram whose denominators are smaller than its own, one on each side, and it is the mediant of
these two, its parents.

## Main definition

* `Published3.Farey.IsParent p v`: `p` is a parent of `v`.
-/

namespace Published3.Farey

/-- The vector `p = (q', a')` is a **Farey parent** of `v = (q, a)`: `q'` lies strictly between `0`
and `q`, and `q' a - a' q` is `1` or `-1`, so that `a' / q'` is a neighbour of `a / q`.  The two
parents add up to `v`.

See more: A. Hatcher, *Topology of Numbers*, Chapter 1
Convention: `(q, a)` and `(-q, -a)` stand for the same fraction, and `p` takes the sign of `v`. -/
def IsParent (p v : ℤ × ℤ) : Prop :=
  (0 < p.1 ∧ p.1 < v.1 ∨ v.1 < p.1 ∧ p.1 < 0) ∧ (p.1 * v.2 - p.2 * v.1).natAbs = 1

end Published3.Farey
