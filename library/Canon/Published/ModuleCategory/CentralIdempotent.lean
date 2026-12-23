/-
Central idempotents of a module category over a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Central idempotents of a module category

The module endofunctors of a module category `M` over a monoidal category `C` form a monoidal
category, the dual of `C` with respect to `M`. Its unit object is the identity functor. The
idempotent endomorphisms of this unit object are the central idempotents of `M`. Where idempotents
split, such an idempotent splits `M` into a direct sum of two module subcategories: the objects on
which it is the identity and those on which it is zero.

* `Published.ModuleCategory.IsCentralIdempotent C e`: the endomorphism `e` of the identity functor
  is a central idempotent.
-/

namespace Published.ModuleCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

/-- An endomorphism `e` of the identity functor of a left module category `M` over `C` is a *central
idempotent* of `M` when it is idempotent and an endomorphism of the identity as a module functor:
`e_{c ⊗ m} = c ⊗ e_m` for all objects `c` of `C` and `m` of `M`. It is the projection of `M` onto a
direct summand.

See more: egno-tensor-categories p.172
See more: egno-tensor-categories p.86 -/
structure IsCentralIdempotent (C : Type*) [Category* C] [MonoidalCategory C] {M : Type*}
    [Category* M] [MonoidalLeftAction C M] (e : 𝟭 M ⟶ 𝟭 M) : Prop where
  /-- The endomorphism is idempotent. -/
  comp_self : e ≫ e = e
  /-- The endomorphism commutes with the action. -/
  app_action (c : C) (m : M) : e.app (c ⊙ₗ m) = c ⊴ₗ e.app m

end Published.ModuleCategory
