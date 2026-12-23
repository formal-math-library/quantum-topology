/-
The Cayley transform of the upper half-plane onto the unit disc.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# The Cayley transform

The linear fractional transformation `z ↦ (z - i) / (z + i)` maps the upper half-plane onto the
unit disc, and the real line onto the unit circle without the point `1`, which is the image of
infinity.  Followed by the rotation that takes `1` to the point `P` of the circle, it takes
infinity to `P`.

## Main definitions

* `Published3.cayleyTransform P z`: the Cayley transform that takes infinity to `P`.
-/

namespace Published3

/-- The **Cayley transform** `z ↦ P (z - i) / (z + i)` that takes the upper half-plane to the unit
disc, `i` to the centre and infinity to the point `P` of the unit circle.  The case `P = 1` is the
transform `z ↦ (z - i) / (z + i)`; the others are followed by the rotation by `P`.

See more: Lebl, Guide to Cultivating Complex Analysis, Example 1.4.1 ; standard
Convention: at the pole `z = -i` the value is `0`. -/
noncomputable def cayleyTransform (P : Circle) (z : ℂ) : ℂ :=
  P * ((z - Complex.I) / (z + Complex.I))

end Published3
