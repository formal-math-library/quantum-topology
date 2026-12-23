/-
The pentagonator of the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.CompanionTensor

/-!
# The pentagonator of tensor products on the homotopy 2-category

The two ways to change the brackets of a fourfold tensor product on the homotopy 2-category of a
dicategory object are isomorphic, because the associator of 0-cells satisfies the pentagon identity.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.pentagonator C`: the pentagonator.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
open scoped CategoryTheory.Prod

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}}

/-- The pentagon identity, with tensor products of isomorphisms. -/
theorem pentagon_tensorHom {A : Type*} [Category A] [MonoidalCategory A] (w x y z : A) :
    ((α_ w x y).hom ⊗ₘ 𝟙 z) ≫ (α_ w (x ⊗ y) z).hom ≫ (𝟙 w ⊗ₘ (α_ x y z).hom) =
      (α_ (w ⊗ x) y z).hom ≫ (α_ w x (y ⊗ z)).hom := by
  simp

/-- The pentagon identity of 1-cells. -/
theorem assocOneIso_pentagon {w x y z w' x' y' z' : C.C₀.carrier} (D : HomBicategory C w w')
    (E : HomBicategory C x x') (F : HomBicategory C y y') (G : HomBicategory C z z') :
    tensorMap (D := ⟨tensorOne (tensorOne D E) F⟩) (D' := ⟨tensorOne D (tensorOne E F)⟩) (E := ⟨G⟩)
        (E' := ⟨G⟩) (assocOneIso D E F).hom (𝟙 G.1) ≫ (assocOneIso D (tensorOne E F) G).hom ≫
      tensorMap (D := ⟨D⟩) (D' := ⟨D⟩) (E := ⟨tensorOne (tensorOne E F) G⟩)
        (E' := ⟨tensorOne E (tensorOne F G)⟩) (𝟙 D.1) (assocOneIso E F G).hom =
    (assocOneIso (tensorOne D E) F G).hom ≫ (assocOneIso D E (tensorOne F G)).hom :=
  assocIso_pentagon ..

variable (C) in
/-- The pentagonator of the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories, an invertible modification. By the pentagon identity the associators of 0-cells have one
composite on both sides. The composites of the associators of the homotopy 2-category are both
isomorphic to the 1-morphism that it gives, and the pentagonator compares them through it.

See more: schommer-pries-thesis-2d-extended-tqft p.298
See more: schommer-pries-thesis-2d-extended-tqft p.212 -/
def pentagonator :
    {π : ∀ A B X D : HomotopyTwoCategory C,
      (tensorAssociator C).tensorHom ((tensorAssociator C).assocApp A B X) (𝟙 D) ≫
          (tensorAssociator C).assocApp A ((tensorAssociator C).tensorObj B X) D ≫
            (tensorAssociator C).tensorHom (𝟙 A) ((tensorAssociator C).assocApp B X D) ≅
        (tensorAssociator C).assocApp ((tensorAssociator C).tensorObj A B) X D ≫
          (tensorAssociator C).assocApp A B ((tensorAssociator C).tensorObj X D) //
      ∀ {A B X D A' B' X' D' : HomotopyTwoCategory C} (f : A ⟶ A') (g : B ⟶ B') (h : X ⟶ X')
        (k : D ⟶ D'),
        (tensorAssociator C).tensorHom ((tensorAssociator C).tensorHom
            ((tensorAssociator C).tensorHom f g) h) k ◁ (π A' B' X' D').hom ≫
              (pasteNat ((tensorAssociator C).assocNat ((tensorAssociator C).tensorHom f g) h k)
                ((tensorAssociator C).assocNat f g ((tensorAssociator C).tensorHom h k))).hom =
          (pasteNat ((tensorAssociator C).tensorNat ((tensorAssociator C).assocNat f g h) (idNat k))
            (pasteNat ((tensorAssociator C).assocNat f ((tensorAssociator C).tensorHom g h) k)
              ((tensorAssociator C).tensorNat (idNat f)
                ((tensorAssociator C).assocNat g h k)))).hom ≫
            (π A B X D).hom ▷ (tensorAssociator C).tensorHom f ((tensorAssociator C).tensorHom g
              ((tensorAssociator C).tensorHom h k))} where
  val A B X D := (liftComp (liftTensor (Iso.refl _) (companionId D))
      (liftComp (Iso.refl _) (liftTensor (companionId A) (Iso.refl _)))).symm ≪≫
    eqToIso (congrArg companionHom (pentagon_tensorHom A.cell B.cell X.cell D.cell)) ≪≫
      liftComp (Iso.refl _) (Iso.refl _)
  property f g h k := Fits.modification
    (((fits_refl (isOver_assocOneIso ((f ×ₘ g) ×ₘ h))).tensorNat (fits_idNat k)).paste
      ((fits_refl (isOver_assocOneIso ((f ×ₘ (tensor C).map (g ×ₘ h)) ×ₘ k))).paste
        ((fits_idNat f).tensorNat (fits_refl (isOver_assocOneIso ((g ×ₘ h) ×ₘ k))))))
    ((fits_refl (isOver_assocOneIso (((tensor C).map (f ×ₘ g) ×ₘ h) ×ₘ k))).paste
      (fits_refl (isOver_assocOneIso ((f ×ₘ g) ×ₘ (tensor C).map (h ×ₘ k)))))
    (pentagon_tensorHom _ _ _ _) (pentagon_tensorHom _ _ _ _)
    (assocOneIso_pentagon f.as g.as h.as k.as)

end StatementNotions.HomotopyTwoCategory
