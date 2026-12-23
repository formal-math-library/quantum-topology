import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Equivalent module categories

Two linear categories with left actions of a monoidal category `C` are equivalent as module
categories when some linear module functor between them is an equivalence.

## Main definitions

* `TensorCat.IsModuleEquivalent k C M N`: `M` and `N` are equivalent module categories.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

/-- Two `k`-linear left module categories `M` and `N` over `C` are equivalent when some module
functor `F` from `M` to `N`, that is a functor with coherent natural isomorphisms
`c ⊙ₗ F m ≅ F (c ⊙ₗ m)`, is `k`-linear and an equivalence of categories.

Convention: the module categories are any `k`-linear categories with an action, and the equivalence is taken `k`-linear, as functors between linear categories are in the source.

See more: egno-tensor-categories p.151 -/
def IsModuleEquivalent (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalLeftAction C M] (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] : Prop :=
  ∃ (F : M ⥤ N) (_ : F.LeftLinear C), F.Additive ∧ F.Linear k ∧ F.IsEquivalence

end TensorCat
