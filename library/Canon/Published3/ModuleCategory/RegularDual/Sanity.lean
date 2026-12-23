/-
Values and tests of right multiplication on the regular module category.
-/
import Canon.Published3.ModuleCategory.RegularDual
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Values and tests of right multiplication

The functor of `X` sends `m` to `m ⊗ X` and commutes with the action of `C` by the associativity
constraint.  Right multiplication is an equivalence: a module endofunctor `F` is right
multiplication by `F 𝟙`, and its endomorphisms are those of the object `F 𝟙`.  It is compatible with
the tensor product of the monoidal opposite and the composition of functors.
-/

namespace Published3.ModuleCategory.RegularDualSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat MonoidalOpposite
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

universe w v u

section General

variable (k : Type w) [Ring k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [∀ X : C, PreservesFiniteColimits (tensorRight X)]

/-- The functor of `X` sends an object `m` to `m ⊗ X`. -/
theorem regularDual_obj_obj (X m : C) :
    ((regularDual k C).obj (mop X)).toFunctor.obj m = m ⊗ X :=
  rfl

/-- The functor of `X` sends a morphism `g` to `g ⊗ X`. -/
theorem regularDual_obj_map (X : C) {m m' : C} (g : m ⟶ m') :
    ((regularDual k C).obj (mop X)).toFunctor.map g = g ▷ X :=
  rfl

/-- The module structure of `- ⊗ X` is the associativity constraint. -/
theorem δₗ_regularDual_obj (X c m : C) :
    δₗ ((regularDual k C).obj (mop X)).toFunctor c m = (α_ c m X).hom :=
  rfl

/-- A morphism `f` goes to the transformation with the components `m ⊗ f`. -/
theorem regularDual_map_app {X Y : C} (f : X ⟶ Y) (m : C) :
    (ModuleEnd.natTrans ((regularDual k C).map f.mop)).app m = m ◁ f :=
  rfl

/-- Every module endofunctor `F` is right multiplication by `F 𝟙`. -/
theorem nonempty_regularDual_iso (F : ModuleEnd k C C) :
    Nonempty ((regularDual k C).obj (mop (F.toFunctor.obj (𝟙_ C))) ≅ F) :=
  ⟨rightMulObjIso k C F⟩

/-- A transformation between right multiplications that commutes with the action comes from exactly
one morphism. -/
theorem existsUnique_regularDual_map {X Y : C}
    (ν : (regularDual k C).obj (mop X) ⟶ (regularDual k C).obj (mop Y)) :
    ∃! f : X ⟶ Y, (regularDual k C).map f.mop = ν := by
  refine ⟨(λ_ X).inv ≫ (ModuleEnd.natTrans ν).app (𝟙_ C) ≫ (λ_ Y).hom, ?_, fun f hf => ?_⟩
  · ext m
    exact (natTrans_app_eq_whiskerLeft k C ν m).symm
  · have h : 𝟙_ C ◁ f = (ModuleEnd.natTrans ν).app (𝟙_ C) :=
      congrArg (fun t => (ModuleEnd.natTrans t).app (𝟙_ C)) hf
    rw [← h]
    exact (by simp : f = (λ_ X).inv ≫ 𝟙_ C ◁ f ≫ (λ_ Y).hom)

/-- The product of `X` and `Y` in the monoidal opposite, which is `Y ⊗ X`, goes to multiplication
first by `Y` and then by `X`, by the associativity constraint. -/
theorem exists_regularDual_tensorObj_iso (X Y : C) :
    ∃ μ : (regularDual k C).obj (mop X) ⊗ (regularDual k C).obj (mop Y) ≅
      (regularDual k C).obj (mop X ⊗ mop Y),
      ∀ m : C, (ModuleEnd.natTrans μ.hom).app m = (α_ m Y X).hom :=
  ⟨rightMulTensorIso k C Y X, fun _ => rfl⟩

/-- The unit object goes to the identity functor, by the unit constraint. -/
theorem exists_regularDual_tensorUnit_iso :
    ∃ ε : 𝟙_ (ModuleEnd k C C) ≅ (regularDual k C).obj (𝟙_ Cᴹᵒᵖ),
      ∀ m : C, (ModuleEnd.natTrans ε.hom).app m = (ρ_ m).inv :=
  ⟨rightMulUnitIso k C, fun _ => rfl⟩

/-- Read as a functor from `C` to the monoidal opposite of the dual category, it is the monoidal
functor `TensorCat.rightMulFunctor`. -/
theorem rightMulFunctor_eq :
    rightMulFunctor k C = mopFunctor C ⋙ regularDual k C ⋙ mopFunctor (ModuleEnd k C C) :=
  rfl

/-- Right multiplication is an equivalence onto the dual category. -/
theorem isEquivalence_regularDual : (regularDual k C).IsEquivalence where
  faithful := ⟨fun {X Y} f g h => Quiver.Hom.unmop_inj
    ((existsUnique_regularDual_map k C _).unique (y₁ := f.unmop) (y₂ := g.unmop) rfl h.symm)⟩
  full := ⟨fun {X Y} ν => by
    obtain ⟨f, hf, -⟩ := existsUnique_regularDual_map k C ν
    exact ⟨f.mop, hf⟩⟩
  essSurj := ⟨fun F => ⟨_, nonempty_regularDual_iso k C F⟩⟩

end General

/-- Rational vector spaces: right multiplication by a plane sends a line to a plane. -/
theorem finrank_regularDual_obj :
    Module.finrank ℚ (((regularDual ℚ (ModuleCat.{0} ℚ)).obj
      (mop (ModuleCat.of ℚ (ℚ × ℚ)))).toFunctor.obj (ModuleCat.of ℚ ℚ)) = 2 := by
  change Module.finrank ℚ (TensorProduct ℚ ℚ (ℚ × ℚ)) = 2
  rw [Module.finrank_tensorProduct, Module.finrank_prod, Module.finrank_self]

end Published3.ModuleCategory.RegularDualSanity
