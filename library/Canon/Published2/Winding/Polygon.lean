import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Polygon.Basic

/-!
# The winding number of a closed polygon

The winding number of a closed polygon in the plane about a point off the polygon is found without
following the path: each edge is seen from the point under an angle between `-π` and `π`, and these
signed angles add up to the winding number times `2π`.

## Main definitions

* `Published2.Winding.polygonWindingNumber P q`: the winding number of the polygon `P` about `q`.
-/

open scoped Real

namespace Published2.Winding

/-- The **winding number of a closed polygon** `P` in the plane about a point `q`: the sum of the
signed angles under which the edges of `P` are seen from `q`, divided by `2π`. The edge from `a` to
`b` is seen under the angle in `(-π, π]` that turns `a - q` to the direction of `b - q`, the
argument of `(b - q) / (a - q)`.

See more: standard textbooks
Convention: the counterclockwise direction is positive; for a point on the polygon the winding number has no meaning, and the value is that of the same formula, with the angle `π` for an edge through `q` and `0` for an edge that ends at `q`. -/
noncomputable def polygonWindingNumber {n : ℕ} (P : Polygon ℂ n) (q : ℂ) : ℝ :=
  (∑ i, Complex.arg ((P (finRotate n i) - q) / (P i - q))) / (2 * π)

end Published2.Winding
