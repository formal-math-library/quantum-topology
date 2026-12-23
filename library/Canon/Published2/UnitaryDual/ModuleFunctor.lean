/-
Unitary module functors.
-/
import Canon.TensorCat.ModuleEnd
import Canon.TensorCat.UnitaryModule

/-!
# Unitary module functors

Let a monoidal category `C` act on categories `M` and `N` with daggers.  A module functor from `M`
to `N` is unitary when it commutes with the daggers and its structure isomorphisms
`c ⊙ F m ≅ F (c ⊙ m)` are unitary.  The unitary module functors from `M` to itself are the objects
of the unitary dual category of `M`.

## Main definitions

* `Published2.UnitaryDual.IsUnitaryModuleFunctor C F`: the module functor `F` is unitary.
* `Published2.UnitaryDual.unitaryModuleEnd C M`: the objects of the unitary dual category.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace Published2.UnitaryDual

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.DaggerCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear

variable (C : Type u₀) [Category.{v₀} C] [MonoidalCategory C]

/-- A module functor `F : M ⥤ N` between categories with daggers, on which the monoidal category `C`
acts, is a **unitary module functor** when it commutes with the daggers and its structure
isomorphisms are unitary: the dagger of `μₗ : c ⊙ F m ⟶ F (c ⊙ m)` is its inverse `δₗ`.

See more: reutter-uniqueness-unitary-structure p.3
See more: reutter-uniqueness-unitary-structure p.7
Convention: linearity of the functor is Mathlib's separate class `Functor.Linear`; the actions are arbitrary, unitary module categories being the case meant. -/
def IsUnitaryModuleFunctor {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M]
    [TensorCat.DaggerCategory M] [MonoidalLeftAction C M] {N : Type u₂} [Category.{v₂} N]
    [Preadditive N] [Linear ℂ N] [TensorCat.DaggerCategory N] [MonoidalLeftAction C N] (F : M ⥤ N)
    [F.LeftLinear C] : Prop :=
  IsDaggerFunctor F ∧ ∀ (c : C) (m : M), dagger (μₗ F c m) = δₗ F c m

variable (M : Type u₁) [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [TensorCat.DaggerCategory M]
  [MonoidalLeftAction C M]

/-- The objects of the **unitary dual category** of a category `M` with a dagger on which `C` acts:
the module functors from `M` to itself that are unitary.  It is a full subcategory of the dual
category of module endofunctors.  If only the unit object acts, these are the dagger functors from
`M` to itself, which form the category `End†(M)`.

See more: reutter-uniqueness-unitary-structure p.3
See more: chen-standard-lambda-lattices p.62
Convention: the second passage has no action and takes all dagger functors from `M` to itself; that is the case in which only the unit object acts. -/
def unitaryModuleEnd : ObjectProperty (ModuleEnd ℂ C M) :=
  fun F => IsUnitaryModuleFunctor C F.toFunctor

end Published2.UnitaryDual
