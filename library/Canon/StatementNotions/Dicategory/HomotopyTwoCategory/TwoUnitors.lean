/-
The 2-unitors of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.UnitComparisons

/-!
# The 2-unitors of tensor products on the homotopy 2-category

In a threefold tensor product on the homotopy 2-category of a dicategory object, the unit can be
removed in two ways, before and after the brackets are changed. The two ways are isomorphic, because
the unitors and the associator of 0-cells satisfy the coherence laws of a monoidal category.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.leftTwoUnitor`,
  `StatementNotions.HomotopyTwoCategory.middleTwoUnitor`,
  `StatementNotions.HomotopyTwoCategory.rightTwoUnitor`: the 2-unitors, for the unit in the first, in
  the second and in the third place.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions.HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable (C : Dicategory smc.{u, v})

/-- The left 2-unitor of the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories: an invertible modification from the left unitor of `A`, with `B`, to the associator
followed by the left unitor of the tensor product of `A` and `B`. Both sides are isomorphic to the
1-morphism that the left unitor of a tensor product of 0-cells gives, and the 2-unitor compares them
through it.

See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.212 -/
def leftTwoUnitor :
    {x : ∀ A B : HomotopyTwoCategory C,
      (tensorAssociator C).tensorHom ((leftUnitor C).hom.app A) (𝟙 B) ≅
        (tensorAssociator C).assocApp (tensorUnit C) A B ≫
          (leftUnitor C).hom.app ((tensorAssociator C).tensorObj A B) //
      ∀ {A B A' B' : HomotopyTwoCategory C} (f : A ⟶ A') (g : B ⟶ B'),
        (tensorAssociator C).tensorHom ((tensorAssociator C).tensorHom (𝟙 (tensorUnit C)) f) g ◁
            (x A' B').hom ≫
              (pasteNat ((tensorAssociator C).assocNat (𝟙 (tensorUnit C)) f g)
                ((leftUnitor C).hom.naturality ((tensorAssociator C).tensorHom f g))).hom =
          ((tensorAssociator C).tensorNat ((leftUnitor C).hom.naturality f) (idNat g)).hom ≫
            (x A B).hom ▷ (tensorAssociator C).tensorHom f g} where
  val A B := (liftTensor (Iso.refl _) (companionId B)).symm ≪≫
    eqToIso (congrArg companionHom (leftUnitor_tensorHom A.cell B.cell)) ≪≫
      liftComp (Iso.refl _) (Iso.refl _)
  property f g := IsComparison.left_naturality f g
    ⟨isCoherent_eqToIso (leftUnitor_tensorHom _ _) _ _⟩
    ⟨isCoherent_eqToIso (leftUnitor_tensorHom _ _) _ _⟩

/-- The middle 2-unitor of the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories: an invertible modification from the right unitor of `A`, with `B`, to the associator
followed by the left unitor of `B`, with `A`. Both sides are isomorphic to the 1-morphism that the
triangle identity of 0-cells gives, and the 2-unitor compares them through it.

See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.212 -/
def middleTwoUnitor :
    {x : ∀ A B : HomotopyTwoCategory C,
      (tensorAssociator C).tensorHom ((rightUnitor C).hom.app A) (𝟙 B) ≅
        (tensorAssociator C).assocApp A (tensorUnit C) B ≫
          (tensorAssociator C).tensorHom (𝟙 A) ((leftUnitor C).hom.app B) //
      ∀ {A B A' B' : HomotopyTwoCategory C} (f : A ⟶ A') (g : B ⟶ B'),
        (tensorAssociator C).tensorHom ((tensorAssociator C).tensorHom f (𝟙 (tensorUnit C))) g ◁
            (x A' B').hom ≫
              (pasteNat ((tensorAssociator C).assocNat f (𝟙 (tensorUnit C)) g)
                ((tensorAssociator C).tensorNat (idNat f)
                  ((leftUnitor C).hom.naturality g))).hom =
          ((tensorAssociator C).tensorNat ((rightUnitor C).hom.naturality f) (idNat g)).hom ≫
            (x A B).hom ▷ (tensorAssociator C).tensorHom f g} where
  val A B := (liftTensor (Iso.refl _) (companionId B)).symm ≪≫
    eqToIso (congrArg companionHom (triangle_tensorHom A.cell B.cell)) ≪≫
      liftComp (Iso.refl _) (liftTensor (companionId A) (Iso.refl _))
  property f g := IsComparison.middle_naturality f g
    ⟨isCoherent_eqToIso (triangle_tensorHom _ _) _ _⟩
    ⟨isCoherent_eqToIso (triangle_tensorHom _ _) _ _⟩

/-- The right 2-unitor of the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories: an invertible modification from the right unitor of the tensor product of `A` and `B` to
the associator followed by the right unitor of `B`, with `A`. Both sides are isomorphic to the
1-morphism that the right unitor of a tensor product of 0-cells gives, and the 2-unitor compares
them through it.

See more: schommer-pries-thesis-2d-extended-tqft p.301
See more: schommer-pries-thesis-2d-extended-tqft p.212 -/
def rightTwoUnitor :
    {x : ∀ A B : HomotopyTwoCategory C,
      (rightUnitor C).hom.app ((tensorAssociator C).tensorObj A B) ≅
        (tensorAssociator C).assocApp A B (tensorUnit C) ≫
          (tensorAssociator C).tensorHom (𝟙 A) ((rightUnitor C).hom.app B) //
      ∀ {A B A' B' : HomotopyTwoCategory C} (f : A ⟶ A') (g : B ⟶ B'),
        (tensorAssociator C).tensorHom ((tensorAssociator C).tensorHom f g) (𝟙 (tensorUnit C)) ◁
            (x A' B').hom ≫
              (pasteNat ((tensorAssociator C).assocNat f g (𝟙 (tensorUnit C)))
                ((tensorAssociator C).tensorNat (idNat f)
                  ((rightUnitor C).hom.naturality g))).hom =
          ((rightUnitor C).hom.naturality ((tensorAssociator C).tensorHom f g)).hom ≫
            (x A B).hom ▷ (tensorAssociator C).tensorHom f g} where
  val A B := eqToIso (congrArg companionHom (rightUnitor_tensorHom A.cell B.cell)) ≪≫
    liftComp (Iso.refl _) (liftTensor (companionId A) (Iso.refl _))
  property f g := IsComparison.right_naturality f g
    ⟨isCoherent_eqToIso_trans (rightUnitor_tensorHom _ _) _⟩
    ⟨isCoherent_eqToIso_trans (rightUnitor_tensorHom _ _) _⟩

end StatementNotions.HomotopyTwoCategory
