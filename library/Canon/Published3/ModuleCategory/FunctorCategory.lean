/-
The category of cocontinuous module functors.
-/
import Canon.CategoryTheory.Monoidal.Module.Category
import Canon.Lemmas.PrTensor.Tensor

/-!
# The category of cocontinuous module functors

Let a tensor category `C` act on the left on `k`-linear categories `M` and `L`. In the Morita theory
of tensor categories in the presentable setting `Hom_C(M, L)` denotes the category of the `C`-module
functors from `M` to `L` that are linear and preserve small colimits.

## Main definitions

* `Published3.CocontinuousModuleFunctor k C M L`: the category `Hom_C(M, L)`.
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor TensorCat

universe u

variable (k : Type u) [Field k] (C : Type (u + 1)) [Category.{u} C] [MonoidalCategory C]
  (M : Type (u + 1)) [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L] [MonoidalLeftAction C L]

/-- The property of a `C`-module functor from `M` to `L` that its underlying functor is `k`-linear
and preserves small colimits. -/
abbrev isCocontinuousModuleFunctor : ObjectProperty (ModuleFunctor C M L) :=
  fun F => IsCocontinuousLinear k F.toFunctor

/-- The category `Hom_C(M, L)` of **cocontinuous module functors**: the `C`-module functors from `M`
to `L` whose underlying functor is `k`-linear and preserves small colimits, and the natural
transformations that commute with the structure isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`.

See more: brochier-jordan-snyder-dualizability p.53 -/
abbrev CocontinuousModuleFunctor : Type (u + 1) :=
  (isCocontinuousModuleFunctor k C M L).FullSubcategory

end Published3
