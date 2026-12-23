/-
A strand of a ribbon category encircled by a loop that carries a coupon.
-/
import Canon.ModifiedTrace

/-!
# Encircling a strand by a loop

In a ribbon category, a vertical strand coloured by an object `X`, with a closed loop coloured by an
object `W` around it, is an endomorphism of `X`. The loop may carry a coupon, an endomorphism `f` of
`W`; without a coupon this is the open Hopf link.

## Main definition

* `Published2.RibbonCategory.encircle θ f X`: the endomorphism of `X` given by the loop that carries
  the coupon `f`.

The twist is an explicit argument `θ : 𝟭 C ≅ 𝟭 C`, as in `TensorCat.IsRibbon`.
-/

namespace Published2.RibbonCategory

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The endomorphism of `X` drawn as a vertical strand coloured `X` with a closed loop around it
that is coloured `W` and carries the coupon `f : W ⟶ W`: the coupon and the double braiding
`X ⊗ W ⟶ W ⊗ X ⟶ X ⊗ W`, closed over `W` by the right partial trace. Strand and loop are directed
so that they have linking number `1`. For `f = 𝟙 W` it is the value of the open Hopf link with
vertical strand `X` and closed component `W`.

Convention: the loop carries a coupon, the identity being the open Hopf link of the source; defined for every automorphism `θ` of the identity functor, the category being a ribbon category when `θ` is its twist.

See more: bcgp-non-semisimple-tqft p.59 -/
def encircle (θ : 𝟭 C ≅ 𝟭 C) {W : C} (f : W ⟶ W) (X : C) : X ⟶ X :=
  ModifiedTrace.rightPartialTrace θ W (X ◁ f ≫ (β_ X W).hom ≫ (β_ W X).hom)

end Published2.RibbonCategory
