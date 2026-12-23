/-
The unitors of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorSymmetry
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory.LevelwiseIso

/-!
# The unit of tensor products on the homotopy 2-category

The tensor product on the homotopy 2-category of a dicategory object in symmetric monoidal
categories has a unit, up to equivalence.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.leftUnitor C`,
  `StatementNotions.HomotopyTwoCategory.rightUnitor C`: the unitors, for a dicategory object `C`.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable (C : Dicategory smc.{u, v})

/-- The transformation from the tensor product with the unit on the left that the left unitors of
0-cells and of 1-cells give. -/
def leftUnitorTrans :
    (Prod.sectR (tensorUnit C) (HomotopyTwoCategory C)).toPseudofunctor.comp (tensor C) ⟶
      Pseudofunctor.id (HomotopyTwoCategory C) where
  app X := companionHom (MonoidalCategory.leftUnitor X.cell).hom
  naturality f := companionSquare (isOver_leftUnitorOne f)
  naturality_naturality η := companionSquare_naturality _ _ (corresponds_leftUnitorOne η)
  naturality_id X := companionSquare_unit _
    ((corresponds_leftUnitorOne_id X).of_eq (sectR_comp_mapId (tensor C) _ X).symm rfl)
  naturality_comp f g := companionSquare_split _ _ _ (corresponds_leftUnitorOne_comp f g _)

/-- The left unitor of the tensor product on the homotopy 2-category of a dicategory object `C` in
symmetric monoidal categories. Its components are the 1-morphisms that the left unitors of 0-cells
give, and its naturality comes from the left unitors of 1-cells.

See more: schommer-pries-thesis-2d-extended-tqft p.300 -/
def leftUnitor :
    (Prod.sectR (tensorUnit C) (HomotopyTwoCategory C)).toPseudofunctor.comp (tensor C) ≌
      Pseudofunctor.id (HomotopyTwoCategory C) :=
  equivalenceOfIso (leftUnitorTrans C) (fun X => MonoidalCategory.leftUnitor X.cell) fun _ => rfl

/-- The transformation from the tensor product with the unit on the right that the right unitors of
0-cells and of 1-cells give. -/
def rightUnitorTrans :
    (Prod.sectL (HomotopyTwoCategory C) (tensorUnit C)).toPseudofunctor.comp (tensor C) ⟶
      Pseudofunctor.id (HomotopyTwoCategory C) where
  app X := companionHom (MonoidalCategory.rightUnitor X.cell).hom
  naturality f := companionSquare (isOver_rightUnitorOne f)
  naturality_naturality η := companionSquare_naturality _ _ (corresponds_rightUnitorOne η)
  naturality_id X := companionSquare_unit _
    ((corresponds_rightUnitorOne_id X).of_eq (sectL_comp_mapId (tensor C) _ X).symm rfl)
  naturality_comp f g := companionSquare_split _ _ _ (corresponds_rightUnitorOne_comp f g _)

/-- The right unitor of the tensor product on the homotopy 2-category of a dicategory object `C` in
symmetric monoidal categories. Its components are the 1-morphisms that the right unitors of 0-cells
give, and its naturality comes from the right unitors of 1-cells.

See more: schommer-pries-thesis-2d-extended-tqft p.300 -/
def rightUnitor :
    (Prod.sectL (HomotopyTwoCategory C) (tensorUnit C)).toPseudofunctor.comp (tensor C) ≌
      Pseudofunctor.id (HomotopyTwoCategory C) :=
  equivalenceOfIso (rightUnitorTrans C) (fun X => MonoidalCategory.rightUnitor X.cell) fun _ => rfl

end StatementNotions.HomotopyTwoCategory
