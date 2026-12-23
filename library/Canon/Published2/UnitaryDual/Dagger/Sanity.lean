/-
Tests for the dagger of the unitary dual category.
-/
import Canon.Lemmas.TensorCat.UnitaryModuleDagger
import Canon.Published2.UnitaryDual.Dagger
import Canon.Published2.UnitaryDual.ModuleFunctor.Sanity

/-!
# Tests for the dagger of the unitary dual category

The dagger is taken on components, respects composition of functors and, for a unitary module
category, is positive.  For a category that acts on itself the dagger of `- ⊗ f` is `- ⊗ f†`.
-/

namespace Published2.UnitaryDualSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.DaggerCategory UnitaryDual
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe v₀ u₀ v₁ u₁ v u

section General

variable {C : Type u₀} [Category.{v₀} C] [MonoidalCategory C]
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [TensorCat.DaggerCategory M]
  [MonoidalLeftAction C M] [Preadditive C] [Linear ℂ C] [ActionLinear ℂ C M]
  (hM : ∀ (c : C) {m m' : M} (f : m ⟶ m'), dagger (c ⊴ₗ f) = c ⊴ₗ dagger f)

/-- The components of the dagger of a morphism are the daggers of its components. -/
theorem natTrans_dagger_app {F G : (unitaryModuleEnd C M).FullSubcategory} (ν : F ⟶ G) (m : M) :
    letI := daggerCategory C hM
    (ModuleEnd.natTrans (dagger ν).hom).app m = dagger ((ModuleEnd.natTrans ν.hom).app m) :=
  rfl

/-- The dagger of the unitary dual category respects the tensor product, the composition of
functors. -/
theorem dagger_tensorHom {F F' G G' : (unitaryModuleEnd C M).FullSubcategory} (ν : F ⟶ F') (ξ : G ⟶ G') :
    letI := daggerCategory C hM
    letI := isMonoidal_unitaryModuleEnd (C := C) (M := M)
    dagger (ν ⊗ₘ ξ) = dagger ν ⊗ₘ dagger ξ := by
  refine ObjectProperty.hom_ext _ (ModuleEnd.hom_ext fun m => ?_)
  change dagger ((ModuleEnd.natTrans ν.hom).app (G.obj.toFunctor.obj m) ≫
      F'.obj.toFunctor.map ((ModuleEnd.natTrans ξ.hom).app m)) =
    dagger ((ModuleEnd.natTrans ν.hom).app (G'.obj.toFunctor.obj m)) ≫
      F.obj.toFunctor.map (dagger ((ModuleEnd.natTrans ξ.hom).app m))
  rw [F.property.1, ← dagger_comp, NatTrans.naturality]

end General

section UnitaryModuleCategory

variable {C : Type u₀} [Category.{v₀} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [IsFusion ℂ C]
  [TensorCat.DaggerCategory C] [IsUnitaryFusion C]
  {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [TensorCat.DaggerCategory M]
  [MonoidalLeftAction C M] [hM : IsUnitaryModuleCategory C M]

/-- The dagger of the unitary dual category of a unitary module category is positive. -/
theorem eq_zero_of_dagger_comp_self {F G : (unitaryModuleEnd C M).FullSubcategory} (ν : F ⟶ G) :
    letI := hM.toIsModuleCategory.toActionLinear
    letI := daggerCategory C (M := M) IsUnitaryModuleCategory.dagger_actionHomRight
    dagger ν ≫ ν = 0 → ν = 0 :=
  fun h => ObjectProperty.hom_ext _ (ModuleEnd.hom_ext fun m =>
    IsUnitaryModuleCategory.eq_zero_of_dagger_comp_self (C := C) _
      (congrArg (fun ξ : G ⟶ G => (ModuleEnd.natTrans ξ.hom).app m) h))

end UnitaryModuleCategory

section Regular

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [∀ X : C, Limits.PreservesFiniteColimits (tensorRight X)]
  [TensorCat.DaggerCategory C]
  (hC : ∀ {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (hα : ∀ X Y Z : C, dagger (α_ X Y Z).hom = (α_ X Y Z).inv)

/-- For `C` acting on itself the dagger of `- ⊗ f` is `- ⊗ f†`. -/
theorem dagger_rightMulMap {X Y : C} (f : X ⟶ Y) :
    letI := daggerCategory C (M := C) fun c {_ _} g => by
      change dagger (c ◁ g) = c ◁ dagger g
      rw [← id_tensorHom, ← id_tensorHom, hC, dagger_id]
    let ν : (⟨rightMul ℂ C X, unitaryModuleEnd_rightMul hC hα X⟩ : (unitaryModuleEnd C C).FullSubcategory) ⟶
        ⟨rightMul ℂ C Y, unitaryModuleEnd_rightMul hC hα Y⟩ := ObjectProperty.homMk (rightMulMap ℂ C f)
    (dagger ν).hom = rightMulMap ℂ C (dagger f) :=
  ModuleEnd.hom_ext fun m => by
    change dagger (m ◁ f) = m ◁ dagger f
    rw [← id_tensorHom, ← id_tensorHom, hC, dagger_id]

end Regular

end Published2.UnitaryDualSanity
