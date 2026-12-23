/-
Module categories over linear monoidal categories: bilinear actions, module categories
over a multitensor category, exact module categories.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Canon.TensorCat.Basic

/-!
# Module categories over tensor categories

An action of a monoidal category `C` on a category `M` is Mathlib's `MonoidalLeftAction C M`:
the module product `c ⊙ₗ m`, the associativity constraint `αₗ c c' m : (c ⊗ c') ⊙ₗ m ≅ c ⊙ₗ c' ⊙ₗ m`
and the unit constraint `λₗ m : 𝟙_ C ⊙ₗ m ≅ m` with the pentagon and triangle laws. This file
adds the conditions under which such an action is a linear module category, and a module
category over a multitensor category in the sense of the theory of tensor categories.

* `TensorCat.ActionLinear k C M`: the action is a linear module category, that is, the module
  product is bilinear on morphisms.
* `TensorCat.IsModuleCategory k C M`: `M` is locally finite abelian, the module product is
  bilinear on morphisms and exact in the first variable.
* `TensorCat.IsExactModuleCategory k C M`: moreover `P ⊙ₗ m` is projective for projective `P`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

universe w v₁ u₁ v₂ u₂

/-- A linear module category: the action of a monoidal category `C` with a `k`-linear structure
on a `k`-linear category `M` is `k`-bilinear on morphisms. That is, `f ⊵ₗ m` is additive and
`k`-linear in `f`, and `c ⊴ₗ g` is additive and `k`-linear in `g`; since
`f ⊙ₗₘ g = f ⊵ₗ _ ≫ _ ⊴ₗ g`, this says that the module product bifunctor `C × M ⥤ M` is
`k`-bilinear.

Convention: the action itself, with its associator, unitor and their diagrams, is Mathlib's `MonoidalLeftAction`, an argument of the class; the class adds the `k`-bilinearity of the action functor, for any semiring `k` and any linear monoidal category.

See more: cooke-excision-skein-categories p.7 -/
class ActionLinear (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] : Prop where
  add_actionHomLeft {c c' : C} (f g : c ⟶ c') (m : M) : (f + g) ⊵ₗ m = f ⊵ₗ m + g ⊵ₗ m
  actionHomRight_add (c : C) {m m' : M} (f g : m ⟶ m') : c ⊴ₗ (f + g) = c ⊴ₗ f + c ⊴ₗ g
  smul_actionHomLeft (r : k) {c c' : C} (f : c ⟶ c') (m : M) : (r • f) ⊵ₗ m = r • f ⊵ₗ m
  actionHomRight_smul (r : k) (c : C) {m m' : M} (f : m ⟶ m') : c ⊴ₗ (r • f) = r • c ⊴ₗ f

/-- A module category over a `k`-linear monoidal category `C` (in the source a multitensor
category over `k`): a locally finite `k`-linear abelian category `M` with an action of `C`
whose module product is bilinear on morphisms and exact in the first variable, that is, for
every object `m` of `M` the functor `c ↦ c ⊙ₗ m` from `C` to `M` preserves finite limits and
finite colimits. Local finiteness is part of the notion, as in the cited definition.

Convention: the acting category `C` is any `k`-linear monoidal category, where the source takes a multitensor category; no clause of the definition uses more of `C`.

See more: egno-tensor-categories p.152 -/
class IsModuleCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M]
    [Linear k M] [MonoidalLeftAction C M] : Prop
    extends IsLocallyFinite k M, ActionLinear k C M where
  preservesFiniteLimits_actionRight (m : M) : PreservesFiniteLimits (actionRight C m)
  preservesFiniteColimits_actionRight (m : M) : PreservesFiniteColimits (actionRight C m)

/-- An exact module category over `C` (in the source a multitensor category with enough
projective objects): a module category `M` over `C` such that `P ⊙ₗ m` is projective in `M`
for every projective object `P` of `C` and every object `m` of `M`.

Convention: the acting category `C` is any `k`-linear monoidal category, where the source takes a multitensor category with enough projective objects; outside that setting the source's condition is used as it stands.

See more: egno-tensor-categories p.155 -/
class IsExactModuleCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
    [Preadditive M] [Linear k M] [MonoidalLeftAction C M] : Prop
    extends IsModuleCategory k C M where
  projective_actionObj (P : C) (m : M) (hP : Projective P) : Projective (P ⊙ₗ m)

end TensorCat
