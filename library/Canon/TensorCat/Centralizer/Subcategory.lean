import Canon.Lemmas.TensorCat.Centralizer
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Centralizers as braided monoidal subcategories

Every centralizer in a braided monoidal category `C`, and in particular the Müger centre,
contains the unit object and is closed under tensor products, isomorphisms and retracts.
These facts are recorded as instances of Mathlib's classes on classes of objects, so that
for a class `P` of objects the full subcategory `(TensorCat.centralizer P).FullSubcategory`
and the full subcategory `(TensorCat.mugerCenter C).FullSubcategory` are braided monoidal
categories, with the tensor product and the braiding of `C`.

Centralizers are also closed under duals: when `C` is right rigid, left rigid or rigid, so are
these full subcategories, with the duals, evaluations and coevaluations of `C`.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

instance centralizer_isMonoidal (P : ObjectProperty C) : (centralizer P).IsMonoidal where
  prop_unit := centralizer_unit P
  prop_tensor _ _ h₁ h₂ := centralizer_tensor h₁ h₂

instance centralizer_isClosedUnderIsomorphisms (P : ObjectProperty C) :
    (centralizer P).IsClosedUnderIsomorphisms where
  of_iso e h := centralizer_of_iso e h

instance centralizer_isStableUnderRetracts (P : ObjectProperty C) :
    (centralizer P).IsStableUnderRetracts where
  of_retract r h := centralizer_of_retract r h

instance mugerCenter_isMonoidal : (mugerCenter C).IsMonoidal :=
  centralizer_isMonoidal ⊤

instance mugerCenter_isClosedUnderIsomorphisms : (mugerCenter C).IsClosedUnderIsomorphisms :=
  centralizer_isClosedUnderIsomorphisms ⊤

instance mugerCenter_isStableUnderRetracts : (mugerCenter C).IsStableUnderRetracts :=
  centralizer_isStableUnderRetracts ⊤

/-- The centralizer of a class of objects of a right rigid braided category is right rigid:
the right dual of an object of the centralizer lies in the centralizer, with the evaluation
and the coevaluation of the ambient category. -/
instance centralizer_rightRigidCategory [RightRigidCategory C] (P : ObjectProperty C) :
    RightRigidCategory (centralizer P).FullSubcategory where
  rightDual X :=
    { rightDual := ⟨X.objᘁ, centralizer_of_exactPairing X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ X.obj X.objᘁ)
          evaluation' := ObjectProperty.homMk (ε_ X.obj X.objᘁ)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation X.obj X.objᘁ)
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation X.obj X.objᘁ) } }

/-- The centralizer of a class of objects of a left rigid braided category is left rigid:
the left dual of an object of the centralizer lies in the centralizer, with the evaluation
and the coevaluation of the ambient category. -/
instance centralizer_leftRigidCategory [LeftRigidCategory C] (P : ObjectProperty C) :
    LeftRigidCategory (centralizer P).FullSubcategory where
  leftDual X :=
    { leftDual := ⟨ᘁX.obj, centralizer_of_exactPairing_left X.property⟩
      exact :=
        { coevaluation' := ObjectProperty.homMk (η_ (ᘁX.obj) X.obj)
          evaluation' := ObjectProperty.homMk (ε_ (ᘁX.obj) X.obj)
          coevaluation_evaluation' := ObjectProperty.hom_ext _
            (ExactPairing.coevaluation_evaluation (ᘁX.obj) X.obj)
          evaluation_coevaluation' := ObjectProperty.hom_ext _
            (ExactPairing.evaluation_coevaluation (ᘁX.obj) X.obj) } }

/-- The centralizer of a class of objects of a rigid braided category is rigid. -/
instance centralizer_rigidCategory [RigidCategory C] (P : ObjectProperty C) :
    RigidCategory (centralizer P).FullSubcategory where

/-- The Müger centre of a right rigid braided category is right rigid. -/
instance mugerCenter_rightRigidCategory [RightRigidCategory C] :
    RightRigidCategory (mugerCenter C).FullSubcategory :=
  centralizer_rightRigidCategory ⊤

/-- The Müger centre of a left rigid braided category is left rigid. -/
instance mugerCenter_leftRigidCategory [LeftRigidCategory C] :
    LeftRigidCategory (mugerCenter C).FullSubcategory :=
  centralizer_leftRigidCategory ⊤

/-- The Müger centre of a rigid braided category is rigid. -/
instance mugerCenter_rigidCategory [RigidCategory C] :
    RigidCategory (mugerCenter C).FullSubcategory where

end TensorCat
