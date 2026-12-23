import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Regular module categories

A monoidal category acts on itself by the tensor product. This file names the module categories
that are equivalent to this one.
-/

namespace Published2.ModuleCategory

open CategoryTheory MonoidalCategory

universe v₁ u₁ v₂ u₂

/-- A module category `M` over a monoidal category `C` is *regular* when it is equivalent, as a
module category, to `C` acting on itself by the tensor product.

See more: egno-tensor-categories p.172
See more: egno-tensor-categories p.153
Convention: C is any monoidal category; over a multitensor category, as in the source, the equivalence is linear because it is isomorphic to c ↦ c ⊙ₗ m for an object m. -/
def IsRegular (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M]
    [MonoidalLeftAction C M] : Prop :=
  ∃ e : C ≌ M, Nonempty (e.functor.LeftLinear C)

end Published2.ModuleCategory
