/-
The colours and directions of the ribbons attached to a base of a coupon.
-/
import Canon.RibbonGraph.Graph

/-!
# The row of a base of a coupon

## Main definitions

* `Published2.CouponRow.row Γ col c top`: the colours and directions at a base of the coupon `c`.
-/

namespace Published2.CouponRow

/-- The colours and directions `(V₁, ε₁), …, (Vₙ, εₙ)` of the ribbons attached to the top base
(`top = true`) or to the bottom base (`top = false`) of the coupon `c` of the ribbon graph `Γ`,
whose ribbons are coloured by `col`.  They are listed in the order in which the ribbons sit along
that base. The direction `εᵢ` is `true`, that is `+`, when the ribbon is directed upwards at the
coupon.

See more: cooke-excision-skein-categories p.4
Convention: upwards means into the coupon at its bottom base and out of the coupon at its top base; the colours may come from any set. -/
def row (Γ : RibbonGraphB) {κ : Type*} (col : Fin Γ.ribbons → κ) (c : Fin Γ.coupons) (top : Bool) :
    List (κ × Bool) :=
  (Γ.legs c top).map fun b ↦ (col b.1, Γ.upward b !top)

end Published2.CouponRow
