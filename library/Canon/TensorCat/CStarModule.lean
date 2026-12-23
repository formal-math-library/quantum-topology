import Canon.TensorCat.UnitaryEquivalence
import Canon.TensorCat.UnitaryModule

/-!
# Unitary module categories with positive forms

A unitary fusion category in the sense of C*-categories is `TensorCat.IsCStarFusion`. Its
unitary module categories, in the same sense, are finite semisimple C*-categories with a
compatible action. The laws of `TensorCat.IsUnitaryModuleCategory`, which ask only that the
dagger be proper, are also satisfied by a dagger whose sign changes between isomorphic copies of
the objects; they follow from those of a C*-module category.

## Main definitions

* `TensorCat.IsCStarModuleCategory C M`: `M` is a finite semisimple C*-category with a unitary
  action of the C*-fusion category `C`.
-/

universe v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

/-- A category `M` with a dagger on which the C*-fusion category `C` acts is a **unitary module
category in the sense of C*-categories** (a C*-module category) when it is a module category
(`TensorCat.IsModuleCategory`) that is finite and semisimple, its dagger makes it a C*-category
(`f† ∘ f` vanishes only for `f = 0` and is `g† ∘ g` for an endomorphism `g` of the source of `f`),
the module product commutes with the daggers, and the associativity and unit constraints of the
action are unitary. The Hermitian forms on the morphisms out of a simple object of `M` are then
positive definite.

See more: reutter-uniqueness-unitary-structure p.7
Convention: the C*-category is given by its two positivity laws, as the morphism spaces are finite-dimensional, and norms are not data. The source's condition that acting with the unit object is a unitary equivalence follows from the unitary unit constraint. -/
class IsCStarModuleCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂)
    [Category.{v₂} M] [MonoidalLeftAction C M] [Preadditive C] [Linear ℂ C] [IsFusion ℂ C]
    [DaggerCategory C] [IsCStarFusion C] [Preadditive M] [Linear ℂ M] [DaggerCategory M] : Prop
    extends IsModuleCategory ℂ C M where
  finite_semisimple : IsFiniteAbelian ℂ M ∧ IsSemisimple M
  eq_zero_of_dagger_comp_self {m m' : M} (f : m ⟶ m') (h : dagger f ≫ f = 0) : f = 0
  cstarPositive : IsCStarPositive M
  dagger_actionHom {c c' : C} {m m' : M} (f : c ⟶ c') (g : m ⟶ m') :
    dagger (f ⊙ₗₘ g) = dagger f ⊙ₗₘ dagger g
  dagger_actionAssocIso (c c' : C) (m : M) : dagger (αₗ c c' m).hom = (αₗ c c' m).inv
  dagger_actionUnitIso (m : M) : dagger (λₗ[C] m).hom = (λₗ[C] m).inv

/-- A C*-module category satisfies the laws of a unitary module category. -/
instance IsCStarModuleCategory.toIsUnitaryModuleCategory {C : Type u₁} [Category.{v₁} C]
    [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M] [Preadditive C]
    [Linear ℂ C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C] [Preadditive M] [Linear ℂ M]
    [DaggerCategory M] [h : IsCStarModuleCategory C M] : IsUnitaryModuleCategory C M :=
  { h with }

end TensorCat
