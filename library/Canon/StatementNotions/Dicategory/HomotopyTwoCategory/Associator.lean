/-
The associator of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorAssociator
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.LevelwiseIso

/-!
# The associator of tensor products on the homotopy 2-category

The tensor product on the homotopy 2-category of a dicategory object in symmetric monoidal
categories is associative up to equivalence.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.tensorAssociator C`: the tensor product with its associator,
  for a dicategory object `C`.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory
open scoped Pseudofunctor.StrongTrans

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}}

/-- The associator of 1-cells is over the associators of 0-cells. -/
theorem isOver_assocOneIso {X Y : (HomotopyTwoCategory C × HomotopyTwoCategory C) ×
    HomotopyTwoCategory C} (f : X ⟶ Y) :
    IsOver (D := (tensorLeftAssoc (tensor C)).map f) (E := (tensorRightAssoc (tensor C)).map f)
      (α_ X.1.1.cell X.1.2.cell X.2.cell).hom (α_ Y.1.1.cell Y.1.2.cell Y.2.cell).hom
      (assocOneIso f.1.1.as f.1.2.as f.2.as).hom :=
  ⟨assocOneIso_source .., assocOneIso_target ..⟩

variable (C) in
/-- The transformation between the two threefold tensor products that the associators of 0-cells and
of 1-cells give. -/
def associatorTrans : tensorLeftAssoc (tensor C) ⟶ tensorRightAssoc (tensor C) where
  app X := companionHom (α_ X.1.1.cell X.1.2.cell X.2.cell).hom
  naturality f := companionSquare (isOver_assocOneIso f)
  naturality_naturality η := companionSquare_naturality _ _ (corresponds_tensorAssoc_map₂ η)
  naturality_id X := companionSquare_unit _ (corresponds_tensorAssoc_mapId X.1.1 X.1.2 X.2)
  naturality_comp f g := companionSquare_split _ _ _ (corresponds_tensorAssoc_mapComp f g _)

variable (C) in
/-- The tensor product on the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories, with its associator. The associator is the 1-morphism that the associator of 0-cells
gives, and its naturality comes from the associator of 1-cells.

See more: bdh-conformal-nets-iv p.5
See more: schommer-pries-tori-detect-invertibility p.7 -/
def tensorAssociator : TensorAssociator (HomotopyTwoCategory C) where
  tensor := tensor C
  associator := equivalenceOfIso (associatorTrans C)
    (fun X => α_ X.1.1.cell X.1.2.cell X.2.cell) (fun _ => rfl)

end StatementNotions.HomotopyTwoCategory
