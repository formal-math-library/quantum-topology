/-
Tests for the tensor equivalence between the Drinfeld centres of a category and of its dual.
-/
import Canon.Published.TensorCategory.CentreToDualCentre
import Canon.TensorCat.DoubleDualFunctor.Sanity
import Canon.TensorCat.DrinfeldCenter.Embedding
import Mathlib

/-!
# Tests for the tensor equivalence between the Drinfeld centres of a category and of its dual

* The equivalence sends a central object to its action, and its tensor structure is the
  associativity of the action; for vector spaces it moves the brackets. It inverts the braidings.
* There is such an equivalence for a multitensor category as a module category over itself, and for
  a nonzero semisimple module category over a fusion category.
-/

namespace Published.TensorCategory

namespace CentreToDualCentreSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction TensorCat
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v₁ u₁ v₂ u₂

section Equivalence

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultitensor k C]
  (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [∀ X : C, PreservesFiniteColimits (actionLeft M X)]
  [(doubleDualFunctor k C M).IsEquivalence]

/-- Value. The tensor equivalence sends a central object to its action on `M`. -/
theorem centreToDualCentre_obj (Z : DrinfeldCenter C) :
    (centreToDualCentre k C M).1.obj Z = centralAction k M Z :=
  rfl

/-- Value. The tensor structure `Z ⊙ₗ Z' ⊙ₗ m ≅ (Z ⊗ Z') ⊙ₗ m` is the associativity of the
action. -/
theorem centreToDualCentre_tensor (Z Z' : DrinfeldCenter C) (m : M) :
    (ModuleEnd.natTrans ((DrinfeldCenter.forget _).map
        ((centreToDualCentre k C M).1.core.μIso Z Z').hom)).app m =
      (αₗ ((DrinfeldCenter.forget C).obj Z) ((DrinfeldCenter.forget C).obj Z') m).inv :=
  rfl

/-- Value. The unit structure `m ≅ 𝟙 ⊙ₗ m` is the unit constraint of the action. -/
theorem centreToDualCentre_unit (m : M) :
    (ModuleEnd.natTrans ((DrinfeldCenter.forget _).map
      (centreToDualCentre k C M).1.core.εIso.hom)).app m = (actionUnitIso (C := C) m).inv :=
  rfl

/-- Property. The equivalence takes the braiding of the centre of `C` to the inverse of the braiding
of the centre of the dual category. -/
theorem centreToDualCentre_braiding (X Y : DrinfeldCenter C) :
    (β_ ((centreToDualCentre k C M).1.obj X) ((centreToDualCentre k C M).1.obj Y)).hom ≫
        ((centreToDualCentre k C M).1.core.μIso Y X).hom ≫
          (centreToDualCentre k C M).1.map (β_ Y X).hom =
      ((centreToDualCentre k C M).1.core.μIso X Y).hom :=
  DrinfeldCenter.hom_ext <| ModuleEnd.hom_ext fun m => by
    change ((αₗ X.1 Y.1 m).inv ≫ (Y.2.β X.1).inv ⊵ₗ m ≫ (αₗ Y.1 X.1 m).hom) ≫
      (αₗ Y.1 X.1 m).inv ≫ (Y.2.β X.1).hom ⊵ₗ m = (αₗ X.1 Y.1 m).inv
    simp

end Equivalence

section Regular

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsMultitensor k C]

/-- Example. A multitensor category `C` is a module category over itself, and the centre of `C` is
tensor equivalent to the centre of the category of the module functors `C ⥤ C`. -/
theorem isTensorEquivalent_regular [∀ X : C, PreservesFiniteColimits (tensorRight X)]
    [∀ X : C, PreservesFiniteColimits (actionLeft C X)] :
    IsTensorEquivalent k (DrinfeldCenter C) (DrinfeldCenter (ModuleEnd k C C)) :=
  have := DoubleDualFunctorSanity.isEquivalence_regular k C
  ⟨(centreToDualCentre k C C).1.toFunctor, (centreToDualCentre k C C).1.core.toMonoidal,
    (centreToDualCentre k C C).2⟩

end Regular

section Fusion

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [ActionLinear k C M] [IsLocallyFinite k M] [IsSemisimple M]
  [∀ X : C, PreservesFiniteColimits (actionLeft M X)]

/-- Example. For a nonzero semisimple module category over a fusion category `C` the centre of `C`
is tensor equivalent to the centre of the dual category. -/
theorem isTensorEquivalent_fusion (m : M) (hm : ¬ IsZero m) :
    IsTensorEquivalent k (DrinfeldCenter C) (DrinfeldCenter (ModuleEnd k C M)) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have : IsIdempotentComplete C := by
    let _ := IsLocallyFinite.toAbelian k C
    infer_instance
  have ih : ∀ p : M, InternalHom C m p := fun p => (nonempty_internalHom k m p).some
  obtain ⟨u', hu⟩ := DoubleCentralizer.exists_retraction_unit k hm ih
  have : (doubleDualFunctor k C M).IsEquivalence :=
    DoubleCentralizer.isDoubleCentralizer_iff.1 (DoubleCentralizer.isDoubleCentralizer ih hu)
  exact ⟨(centreToDualCentre k C M).1.toFunctor, (centreToDualCentre k C M).1.core.toMonoidal,
    (centreToDualCentre k C M).2⟩

end Fusion

section VectorSpaces

universe u

variable (K : Type u) [Field K]

/-- The tensor product of vector spaces is right exact. -/
theorem preservesFiniteColimits_vectorSpace (V : FGModuleCat.{u} K) :
    PreservesFiniteColimits (actionLeft (FGModuleCat.{u} K) V) :=
  inferInstanceAs (PreservesFiniteColimits (tensorLeft V))

attribute [local instance] preservesFiniteColimits_vectorSpace

/-- Example. For vector spaces the tensor structure moves the brackets. -/
theorem centreToDualCentre_tensor_vectorSpace [IsMultitensor K (FGModuleCat.{u} K)]
    [(doubleDualFunctor K (FGModuleCat.{u} K) (FGModuleCat.{u} K)).IsEquivalence]
    (V W X : FGModuleCat.{u} K) (v : V) (w : W) (x : X) :
    ((ModuleEnd.natTrans ((DrinfeldCenter.forget _).map
        ((centreToDualCentre K (FGModuleCat.{u} K) (FGModuleCat.{u} K)).1.core.μIso
          ((DrinfeldCenter.ofBraided (FGModuleCat.{u} K)).obj V)
          ((DrinfeldCenter.ofBraided (FGModuleCat.{u} K)).obj W)).hom)).app X).hom.hom
      (v ⊗ₜ[K] (w ⊗ₜ[K] x)) = (v ⊗ₜ[K] w) ⊗ₜ[K] x :=
  rfl

end VectorSpaces

end CentreToDualCentreSanity

end Published.TensorCategory
