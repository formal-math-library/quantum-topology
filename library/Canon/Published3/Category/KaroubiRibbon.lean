/-
The ribbon structure on the idempotent completion of a ribbon category.
-/
import Canon.Lemmas.CategoryTheory.KaroubiRibbon
import Canon.TensorCat.RibbonStructure

/-!
# The idempotent completion of a ribbon category

The objects of the idempotent completion of a category are the pairs `(X, p)` of an object `X` and
an idempotent `p : X ⟶ X`.  For a braided monoidal category with duals it is again one: the tensor
product, the braiding and the duals are those of the category, cut down by the idempotents.  A
ribbon structure on the category gives one on its idempotent completion.

## Main definition

* `Published3.IdempotentCompletion.ribbonStructure`: this ribbon structure.
-/

namespace Published3.IdempotentCompletion

open CategoryTheory MonoidalCategory Idempotents

universe v u

attribute [local instance] Karoubi.monoidalCategoryStruct Karoubi.monoidalCategory
  Karoubi.braidedCategory Karoubi.rightRigidCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The ribbon structure on the idempotent completion of a ribbon category.  The twist of an object
`(X, p)`, where `p` is an idempotent endomorphism of `X`, is `θ_X ∘ p` for the twist `θ` of the
category.

See more: standard textbooks -/
def ribbonStructure (r : TensorCat.RibbonStructure C) : TensorCat.RibbonStructure (Karoubi C) where
  twist := Karoubi.natIsoId r.twist
  isRibbon := Karoubi.isRibbon_natIsoId r.isRibbon

end Published3.IdempotentCompletion
