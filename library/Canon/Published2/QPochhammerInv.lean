import Canon.Algebra.BigOperators.QPochhammer
import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# The reciprocal q-Pochhammer symbol

Sums with the denominators `(q)_n = (1 - q)(1 - q ^ 2) ⋯ (1 - q ^ n)`, such as the tetrahedron
index, are often taken over all the integers `n`. The terms with a negative `n` are then left out by
the rule that the reciprocal of `(q)_n` is `0` for them.

## Main definitions

* `Published2.qPochhammerInv`: the reciprocal of the q-Pochhammer symbol, for every integer.
-/

namespace Published2

/-- The *reciprocal q-Pochhammer symbol* `1 / (x)_n` of an element `x` of a commutative ring and an
integer `n`: the inverse of `(x)_n = (1 - x)(1 - x ^ 2) ⋯ (1 - x ^ n)` for `n ≥ 0`, and `0` for
`n < 0`.

See more: garoufalidis-3d-index-ideal p.3
Convention: `x` is the variable `q` of the integer Laurent series in the source and any element of a commutative ring here; where `(x)_n` has no inverse the value is `0`. -/
noncomputable def qPochhammerInv {R : Type*} [CommRing R] (x : R) : ℤ → R
  | (n : ℕ) => Ring.inverse (qPochhammerSelf x n)
  | Int.negSucc _ => 0

end Published2
