/-
The torus with one boundary component.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# The one-holed torus

The torus `S¹ × S¹` without an open disc is the compact orientable surface of genus one with one
boundary circle.

## Main definitions

* `Published3.oneHoledTorus`: the torus without the points at distance less than `1` from its
  neutral element.
-/

namespace Published3

/-- The *one-holed torus*: the torus `S¹ × S¹` without an open disc about its neutral element
`(1, 1)`. The disc consists of the pairs `(z, w)` with `|z - 1| < 1` and `|w - 1| < 1`, a product of
two open arcs.

See more: bakalov-kirillov-lego-teichmuller-game p.14
See more: ozsvath-szabo-knot-invariants p.50
Convention: the disc that is removed is the open ball of radius 1 about `(1, 1)`, for the maximum of the distances in the two factors; by the sources any open disc will do. -/
def oneHoledTorus : Set (Circle × Circle) :=
  (Metric.ball 1 1)ᶜ

end Published3
