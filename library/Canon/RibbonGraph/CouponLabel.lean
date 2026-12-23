/-
Labels of the coupons of a ribbon graph whose ribbons are coloured by objects of a monoidal
category with duals.
-/
import Canon.RibbonGraph.Graph

/-!
# Labels of coupons

Let `Γ` be a ribbon graph whose ribbons carry objects of a monoidal category `C` with duals.
The ribbons attached to the bottom base of a coupon have colours `V₁, …, Vₙ`, in order, and
those attached to its top base have colours `W₁, …, Wₘ`; each of them is directed upwards or
downwards at the coupon.  A label of the coupon is a morphism
`V₁^ε₁ ⊗ ⋯ ⊗ Vₙ^εₙ ⟶ W₁^δ₁ ⊗ ⋯ ⊗ Wₘ^δₘ`, where a ribbon directed upwards contributes its colour
and a ribbon directed downwards the dual of its colour.  A colouring of `Γ` consists of the
colours of the ribbons and a label of every coupon.

## Main definitions

* `RibbonGraphB.CouponLabel Γ col c`: the labels of the coupon `c` of `Γ` for the colours `col`
  of the ribbons.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The labels of the coupon `c` of a ribbon graph `Γ` whose ribbons carry the colours `col`,
objects of a monoidal category with duals: the morphisms
`V₁^ε₁ ⊗ ⋯ ⊗ Vₙ^εₙ ⟶ W₁^δ₁ ⊗ ⋯ ⊗ Wₘ^δₘ`, where `V₁, …, Vₙ` are the colours of the ribbons
attached to the bottom base of the coupon and `W₁, …, Wₘ` those of the ribbons attached to its
top base, both in the order of attachment, and `X^+ = X`, while `X^- = Xᘁ` is the dual.

The sign of a ribbon is `+` when the ribbon is directed upwards at the coupon.  A ribbon attached
to the bottom base hangs below the coupon: it is directed upwards, towards the coupon, when the
attached base is the one at which the ribbon ends, that is, its top base if its direction is `+`
and its bottom base if its direction is `-`.  A ribbon attached to the top base stands above the
coupon: it is directed upwards, away from the coupon, when the attached base is the one at which
the ribbon starts.  A base of the coupon to which nothing is attached carries the unit object.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.22
Convention: stated for every monoidal category with right duals, the source's being the weight modules of quantum `sl(2)`; the category need not be strict: products are bracketed to the right and the dual is the right dual. -/
abbrev CouponLabel (Γ : RibbonGraphB) (col : Fin Γ.ribbons → C) (c : Fin Γ.coupons) : Type v :=
  tensorList ((Γ.legs c false).map fun b => if b.2 == Γ.dir b.1 then col b.1 else (col b.1)ᘁ) ⟶
    tensorList ((Γ.legs c true).map fun b => if b.2 != Γ.dir b.1 then col b.1 else (col b.1)ᘁ)

end RibbonGraphB
