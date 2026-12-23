/-
Tensor products on the homotopy 2-category of a dicategory object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorLaws
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory
import Mathlib.CategoryTheory.Bicategory.Product

/-!
# Tensor products on the homotopy 2-category of a dicategory object

A dicategory object in symmetric monoidal categories has tensor products of 0-cells, of 1-cells and
of 2-cells. They form a pseudofunctor on the homotopy 2-category.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.tensor C`: the tensor product, for a dicategory object `C`.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomotopyTwoCategory

open HomBicategory HomotopyOneCategory
open scoped CategoryTheory.Prod

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

variable {C : Dicategory smc.{u, v}} {a a' b b' : C.C₀.carrier}

/-- The tensor product of the classes of two 2-morphisms. -/
def tensorClass {D D' : HomotopyOneCategory (HomBicategory C a a')}
    {E E' : HomotopyOneCategory (HomBicategory C b b')} : (D ⟶ D') → (E ⟶ E') →
      ((⟨tensorOne D.as E.as⟩ : HomotopyOneCategory (HomBicategory C (a ⊗ b) (a' ⊗ b'))) ⟶
        ⟨tensorOne D'.as E'.as⟩) :=
  Quotient.map₂ tensorTwo fun _ _ i _ _ j =>
    ((isTensorTwo_tensorTwo _ _).congr i j).unique (isTensorTwo_tensorTwo _ _)

variable (C) in
/-- The tensor product on the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories, as a pseudofunctor on pairs. The tensor products of 0-cells, of 1-cells and of 2-cells
are its values. Composition and identities of 1-cells are symmetric monoidal functors, and their
comparisons of tensor products are the constraints.

See more: bdh-conformal-nets-iv p.5
See more: schommer-pries-tori-detect-invertibility p.7 -/
def tensor : HomotopyTwoCategory C × HomotopyTwoCategory C ⥤ᵖ HomotopyTwoCategory C where
  obj X := ⟨X.1.cell ⊗ X.2.cell⟩
  map f := ⟨tensorOne f.1.as f.2.as⟩
  map₂ η := tensorClass η.1 η.2
  map₂_id f := Quotient.sound ((isTensorTwo_tensorTwo _ _).unique (isTensorTwo_id f.1.as f.2.as))
  map₂_comp := fun ⟨η, η'⟩ ⟨θ, θ'⟩ => by
    induction η using Quotient.ind
    induction η' using Quotient.ind
    induction θ using Quotient.ind
    induction θ' using Quotient.ind
    exact Quotient.sound ((isTensorTwo_tensorTwo _ _).unique
      ((isTensorTwo_tensorTwo _ _).comp (isTensorTwo_tensorTwo _ _)))
  mapId X := companionIso (tensorIdOneIso X.1.cell X.2.cell) (isEqToHom_tensorIdOneIso_source _ _)
    (isEqToHom_tensorIdOneIso_target _ _)
  mapComp f g := companionIso (interchangeOne f.1.as g.1.as f.2.as g.2.as)
    (isEqToHom_interchangeOne_source _ _ _ _) (isEqToHom_interchangeOne_target _ _ _ _)
  map₂_whisker_left := fun f _ _ ⟨η, η'⟩ => by
    induction η using Quotient.ind
    induction η' using Quotient.ind
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homMk_whiskerL_interchangeTwo ..
  map₂_whisker_right := fun ⟨η, η'⟩ f => by
    induction η using Quotient.ind
    induction η' using Quotient.ind
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact homMk_whiskerR_interchangeTwo ..
  map₂_associator f g h := by
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv,
      ← Bicategory.whiskerLeftIso_inv, Iso.eq_comp_inv, Category.assoc, Category.assoc]
    exact homMk_tensorTwo_assocOne f.1.as g.1.as h.1.as f.2.as g.2.as h.2.as
  map₂_left_unitor f := by
    rw [← Category.assoc]
    exact homMk_tensorTwo_leftOne f.1.as f.2.as
  map₂_right_unitor f := by
    rw [← Category.assoc]
    exact homMk_tensorTwo_rightOne f.1.as f.2.as

end StatementNotions.HomotopyTwoCategory
