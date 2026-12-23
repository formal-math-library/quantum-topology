import Canon.TensorCat.UnitaryModule
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Unitary equivalences of module categories

Let a monoidal category `C` act on two dagger categories `M` and `N`. A `C`-module functor is a
functor `F : M ⥤ N` with coherent natural isomorphisms between `c ⊙ F m` and `F (c ⊙ m)`,
Mathlib's `Functor.LeftLinear`. It is a unitary module equivalence when it is a dagger functor,
linear and an equivalence of categories, and these isomorphisms are unitary.

## Main definitions

* `TensorCat.IsUnitaryModuleEquivalence C F`: the module functor `F` is a unitary module
  equivalence.
-/

universe v₀ u₀ v₁ u₁ v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory

/-- A module functor `F : M ⥤ N` between dagger categories with an action of the monoidal
category `C` is a **unitary module equivalence** when it is `ℂ`-linear, an equivalence of
categories, commutes with the daggers, and every structure isomorphism is unitary: the adjoint of
`μₗ : c ⊙ F m ⟶ F (c ⊙ m)` is its inverse `δₗ`.

See more: reutter-uniqueness-unitary-structure p.7
Convention: the source asks for a ∗-equivalence of the underlying categories, which for semisimple C*-categories is the same as a dagger functor that is an equivalence (the source's p.10); the actions are arbitrary, unitary module categories being the case meant. -/
def IsUnitaryModuleEquivalence (C : Type u₀) [Category.{v₀} C] [MonoidalCategory C]
    {M : Type u₁} [Category.{v₁} M] [Preadditive M] [Linear ℂ M] [DaggerCategory M]
    [MonoidalLeftAction C M] {N : Type u₂} [Category.{v₂} N] [Preadditive N] [Linear ℂ N]
    [DaggerCategory N] [MonoidalLeftAction C N] (F : M ⥤ N) [F.LeftLinear C] : Prop :=
  F.Additive ∧ F.Linear ℂ ∧ F.IsEquivalence ∧ IsDaggerFunctor F ∧
    ∀ (c : C) (m : M), dagger (Functor.LaxLeftLinear.μₗ F c m) = Functor.OplaxLeftLinear.δₗ F c m

end TensorCat
