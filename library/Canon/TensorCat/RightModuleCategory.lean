/-
Right module categories over linear monoidal categories, their equivalences and
indecomposability.
-/
import Canon.CategoryTheory.Monoidal.Action.Indecomposable
import Canon.CategoryTheory.Monoidal.Action.Linear
import Canon.TensorCat.Basic
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Right module categories

A right action of a monoidal category `C` on a category `M` is Mathlib's
`MonoidalRightAction C M`: the product `m ⊙ᵣ c` with its associativity and unit constraints.

* `TensorCat.IsRightModuleCategory k C M`: `M` is locally finite abelian and the product is
  bilinear on morphisms and exact in the variable of `C`.
* `TensorCat.IsRightModuleEquivalent k C M N`: some `k`-linear module functor `M ⥤ N` is an
  equivalence of categories.
* `TensorCat.IsIndecomposableRightModuleCategory C M`: `M` is not zero and is not equivalent to a
  direct sum of two module categories that are both not zero.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalRightAction

universe w v₁ u₁ v₂ u₂ v₃ u₃

/-- A right module category over a `k`-linear monoidal category `C`: a locally finite `k`-linear
abelian category `M` with a right action of `C` whose module product is bilinear on morphisms and
exact in the variable of `C`, that is, for every object `m` of `M` the functor `c ↦ m ⊙ᵣ c`
preserves finite limits and finite colimits.

Convention: the acting category `C` is any `k`-linear monoidal category with bilinear tensor product, where the source takes a multitensor category.

See more: egno-tensor-categories p.152 -/
class IsRightModuleCategory (k : Type w) [Field k] (C : Type u₁) [Category.{v₁} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] : Prop
    extends IsLocallyFinite k M, IsLinearRightAction k C M where
  preservesFiniteLimits_actionLeft (m : M) : PreservesFiniteLimits (actionLeft C m)
  preservesFiniteColimits_actionLeft (m : M) : PreservesFiniteColimits (actionLeft C m)

/-- Two `k`-linear right module categories `M` and `N` over `C` are equivalent when some module
functor from `M` to `N`, that is a functor `F` with coherent natural isomorphisms
`F m ⊙ᵣ c ≅ F (m ⊙ᵣ c)`, is `k`-linear and an equivalence of categories.

Convention: the module categories are `k`-linear and the equivalence is taken `k`-linear, as the functors between linear categories of the source are.

See more: egno-tensor-categories p.151 -/
def IsRightModuleEquivalent (k : Type w) [Semiring k] (C : Type u₁) [Category.{v₁} C]
    [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] (N : Type u₃) [Category.{v₃} N] [Preadditive N] [Linear k N]
    [MonoidalRightAction C N] : Prop :=
  ∃ (F : M ⥤ N) (_ : F.RightLinear C), F.Additive ∧ F.Linear k ∧ F.IsEquivalence

/-- A right module category `M` over `C` is indecomposable when it is not zero and it is not
equivalent to a direct sum of two module categories that are both not zero: it is indecomposable
as a left module category over `C` with the opposite tensor product.

Convention: the zero module category is not indecomposable.

See more: egno-tensor-categories p.152 -/
def IsIndecomposableRightModuleCategory (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C]
    (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction C M] : Prop :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction C M
  IsIndecomposableModuleCategory Cᴹᵒᵖ M

end TensorCat
