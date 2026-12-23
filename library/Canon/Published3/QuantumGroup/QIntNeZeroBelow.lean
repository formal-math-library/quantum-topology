/-
Parameters with nonzero quantum integers below a level.
-/
import Canon.QuantumGroup.QNumber
import Mathlib.Algebra.Field.Defs

/-!
# Nonzero quantum integers below a level

The quantum `6j`-symbols of level `r`, and with them the Turaev–Viro state sum of this level, have
products of the quantum integers `[1], …, [r - 1]` in their denominators.

## Main definitions

* `Published3.QIntNeZeroBelow v r`: none of the quantum integers `[1], …, [r - 1]` vanishes at the
  parameter `v`.
-/

namespace Published3

/-- The condition that the **quantum integers below the level `r` are nonzero** at the element `v`
of a field: none of `[1], [2], …, [r - 1]` vanishes, where `[n] = v^(n-1) + v^(n-3) + ⋯ + v^(1-n)`.
It holds when `v ^ 2` is a primitive `r`-th root of unity, which is the parameter of the
Turaev–Viro state sum of level `r`.

See more: standard textbooks
Convention: nothing is asked of `[r]` itself, which vanishes when `v ^ 2` is a primitive `r`-th root of unity with `r ≥ 2`; for `r ≤ 2` the condition always holds. -/
def QIntNeZeroBelow {k : Type*} [Field k] (v : kˣ) (r : ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n < r → QuantumGroup.qInt v n ≠ 0

end Published3
