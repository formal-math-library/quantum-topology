/-
The ribbon structure on the Drinfeld centre of a spherical category.
-/
import Canon.Lemmas.Links3.Category.CentreRibbon
import Canon.TensorCat.RibbonStructure

/-!
# The ribbon structure on the Drinfeld centre of a spherical category

The Drinfeld centre of a spherical category has a braiding and the pivotal structure of the
category.  When the trace pairing of the category is non-degenerate, the two make the centre a
ribbon category.

## Main definition

* `Published3.DrinfeldCenter.ribbonStructure`: this ribbon structure.
-/

noncomputable section

namespace Published3.DrinfeldCenter

open CategoryTheory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

/-- The ribbon structure on the Drinfeld centre of a spherical category `C` whose trace pairing is
non-degenerate.  Its twist `θ` is determined by `ψ_X = u_X ∘ θ_X`, where `ψ_X : X ≅ X**` is the
pivotal isomorphism of the centre, which is that of `C` on the underlying object, and
`u_X : X ≅ X**` is the Drinfeld isomorphism of the braiding of the centre.

See more: muger-subfactors-categories-ii p.39 -/
def ribbonStructure (C : Type u) [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
    [PivotalCategoryB C] [IsSpherical C] [Preadditive C] [MonoidalPreadditive C]
    (hC : IsNonDegenerate C) : TensorCat.RibbonStructure (TensorCat.DrinfeldCenter C) where
  twist := TensorCat.pivotalTwist (TensorCat.DrinfeldCenter C) pivotalIso pivotalIso_naturality
  isRibbon := isRibbon_pivotalTwist hC

end Published3.DrinfeldCenter
