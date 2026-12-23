/-
Units and the order of factors in tensor products of a dicategory object.
-/
import Canon.StatementNotions.Dicategory.HomotopyTwoCategory
import Canon.StatementNotions.Dicategory.TensorInterchange

/-!
# Units and symmetry of tensor products

In a dicategory object in symmetric monoidal categories, a tensor product with an identity of the
unit is isomorphic to its other factor, and the tensor products of two 1-morphisms in the two orders
are isomorphic.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.tensorUnit`: the unit.
* `StatementNotions.HomBicategory.leftUnitorOne`, `StatementNotions.HomBicategory.rightUnitorOne`: the
  isomorphisms for the identity of the unit.
* `StatementNotions.HomBicategory.braidingOne`: the isomorphism for the two orders.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

namespace Smc

variable {X Y : smc.{u, v}.Obj} {x y a b : Y.carrier}

/-- An isomorphism of `x` with a tensor product whose first factor is the image of the unit under a
symmetric monoidal functor: an isomorphism of `x` with the second factor. -/
def cancelUnit (l : X ⟶ Y) (e : x ≅ l.toFunctor.obj (𝟙_ X.carrier) ⊗ y) : x ≅ y :=
  e ≪≫ ((unitComparison l).symm ⊗ᵢ Iso.refl y) ≪≫ λ_ y

/-- Isomorphisms with tensor products of the same factors in the two orders: an isomorphism between
their sources. -/
def swapTensor (e : x ≅ a ⊗ b) (e' : y ≅ b ⊗ a) : x ≅ y :=
  e ≪≫ β_ a b ≪≫ e'.symm

end Smc

namespace HomBicategory

open Smc

variable {C : Dicategory smc.{u, v}} {a a' b b' : C.C₀.carrier}

variable (C) in
/-- The identity of the unit. -/
abbrev unitOne : HomBicategory C (𝟙_ C.C₀.carrier) (𝟙_ C.C₀.carrier) :=
  idOne C (𝟙_ C.C₀.carrier)

/-- The tensor product of the identity of the unit with a 1-morphism is isomorphic to it. -/
def leftUnitorOne (D : HomBicategory C a a') : (tensorOne (unitOne C) D).1 ≅ D.1 :=
  cancelUnit C.id₁ (tensorOneIso (unitOne C) D)

/-- The tensor products of two 1-morphisms in the two orders are isomorphic. -/
def braidingOne (D : HomBicategory C a a') (E : HomBicategory C b b') :
    (tensorOne D E).1 ≅ (tensorOne E D).1 :=
  swapTensor (tensorOneIso D E) (tensorOneIso E D)

/-- The tensor product of a 1-morphism with the identity of the unit is isomorphic to it. -/
def rightUnitorOne (D : HomBicategory C a a') : (tensorOne D (unitOne C)).1 ≅ D.1 :=
  braidingOne D (unitOne C) ≪≫ leftUnitorOne D

end HomBicategory

/-- The unit of the tensor product on the homotopy 2-category of a dicategory object. -/
abbrev HomotopyTwoCategory.tensorUnit (C : Dicategory smc.{u, v}) : HomotopyTwoCategory C :=
  ⟨𝟙_ C.C₀.carrier⟩

end StatementNotions
