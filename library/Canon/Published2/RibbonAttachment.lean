/-
Attaching a ribbon to a coupon in space.
-/
import Canon.RibbonGraph.Diagram

/-!
# Ribbons attached to coupons

In a ribbon graph the ribbons that do not close up end on the bases of coupons. A ribbon is given
here by its core curve with the normal vectors on its front side, and a coupon by a parametrised
square.

## Main definition

* `Published2.IsRibbonAttached`: a ribbon is attached by one of its bases to a base of a coupon.
-/

namespace Published2

/-- The ribbon with core curve `γ` and normal vectors `ν` is attached by its base `e` to the base
`top` of the coupon `κ`, at the point of this base with first coordinate `x`.

The core of the ribbon ends at that point. There the ribbon continues the coupon across its base:
the core is tangent to the coupon and leads away from it, and the front side of the ribbon, to which
`ν` points, is the front side of the coupon, from which its two partial derivatives are seen in
counterclockwise order.

See more: frs-tft-construction-rcft p.21
See more: cooke-excision-skein-categories p.4
Convention: a ribbon is recorded by its core on `[0, 1]` and the normals on its front side; the coupon is the image of the unit square, its bottom base at height 0 and its top base at height 1; the core may meet the base at any angle. -/
def IsRibbonAttached (γ ν : ℝ → ℝ × ℝ × ℝ) (κ : ℝ × ℝ → ℝ × ℝ × ℝ) (e top : Bool) (x : ℝ) : Prop :=
  RibbonGraphB.IsLegAt γ ν κ e top x

end Published2
