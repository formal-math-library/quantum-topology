/-
The identity tangle of the cylinder.
-/
import Canon.Skein.RelativeKauffman

/-!
# The identity tangle of the cylinder

Tangles of the cylinder `x² + y² ≤ 1`, `0 ≤ z ≤ 1` with framed points on its top line `x = 0`,
`y = 1` and on its bottom line `x = 0`, `y = -1` are multiplied by stacking (`Skein.IsStacking`).
Up to isotopy this product has a unit, the tangle of the straight vertical ribbons between the
upper and the lower framed points.

## Main definition

* `Published2.CylinderTangle.identity ξ`: the identity tangle over the framed points `ξ`.
-/

open Set

namespace Published2.CylinderTangle

/-- The **identity tangle** of the cylinder over the framed points `ξ`: the union of the straight
ribbons `J × I`, one for each framed point `J`, that join `J` to its mirror image in the middle
plane `y = 0` of the cylinder.

See more: goodman-hauschild-affine-bmw p.4
Convention: the cylinder is the one of `Skein.IsStacking`, its height is the coordinate `y`, and a framed point is the image of `[-1, 1]` under a map `ξ i`; the framed points at the top and at the bottom are both listed in `ξ`, so that a ribbon may be listed twice. -/
def identity {k : ℕ} (ξ : Fin k → ℝ → EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  ⋃ i, ⋃ t ∈ Icc (-1 : ℝ) 1, segment ℝ (ξ i t) !₂[ξ i t 0, -ξ i t 1, ξ i t 2]

end Published2.CylinderTangle
