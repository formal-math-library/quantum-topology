/-
The order of the fourth power of a root of unity.
-/
import Mathlib.GroupTheory.OrderOfElement

/-!
# The integer `m = ord(ζ⁴)`

For a complex root of unity `ζ`, the centre of the skein algebra at `ζ` is described through the
order `m` of `ζ⁴`.  `Skein.orderOfFourthPower ζ` is this integer, for an element `ζ` of any
monoid.  The tests prove, for complex roots of unity, the formula
`m = ord(ζ) / gcd(4, ord(ζ))`, the description of `m` as the least positive exponent that kills
`ζ⁴`, and the values at roots of unity of small order.
-/

namespace Skein

/-- The integer `m = ord(ζ⁴)` attached to a root of unity `ζ`: the order of `ζ ^ 4`, that is,
the least positive `k` with `(ζ ^ 4) ^ k = 1`.  It is stated for an element of any monoid; the
source's `ζ` is a complex root of unity.

See more: fkl-dimension-trace p.8; fkl-dimension-trace p.8
Convention: for an element of infinite order (a complex number that is no root of unity) the value is 0, as for Mathlib's order of an element. -/
noncomputable def orderOfFourthPower {M : Type*} [Monoid M] (ζ : M) : ℕ :=
  orderOf (ζ ^ 4)

end Skein
