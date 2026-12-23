/-
The braiding of a rack.
-/
import Mathlib.Algebra.Quandle

/-!
# The braiding of a rack

A rack `X` gives a solution of the Yang–Baxter equation on the set `X`, the map
`(x, y) ↦ (y, x * y)` of `X × X`. In Mathlib's notation the operation of a rack is a left action,
`x * y = y ◃ x`.

## Main definitions

* `Published.Quandle.braiding X`: the braiding of a rack `X`.
-/

open Quandles

namespace Published.Quandle

/-- The braiding of a rack `X`: the map `(x, y) ↦ (y, x * y)` of `X × X`, where `x * y` is `y ◃ x` in
Mathlib's notation. It satisfies the Yang–Baxter equation.

See more: standard textbooks
Convention: `X` may be any set with a self-distributive operation; if it is not a rack the map is not bijective. -/
def braiding (X : Type*) [Shelf X] (p : X × X) : X × X :=
  (p.2, p.2 ◃ p.1)

end Published.Quandle
