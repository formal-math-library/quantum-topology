/-
Cocontinuous module functors between module categories in the presentable setting, after
Brochier, Jordan and Snyder, On dualizability of braided tensor categories.
-/
import Canon.PrTensor.Bimodule

/-!
# Cocontinuous module functors

Let `C`, `D` and `E` be tensor categories in the presentable setting, let `M` be a
`C`–`D`-bimodule category and `N` a `C`–`E`-bimodule category.

## Main definitions

* `Published5.CocontinuousModuleFunctor M N`: a `C`-module functor from `M` to `N` that is linear
  and preserves small colimits.
-/

namespace Published5

open CategoryTheory MonoidalCategory PrTensor

open scoped MonoidalLeftAction

universe u

variable {k : Type u} [Field k] {C D E : TensCat k}

/-- A cocontinuous `C`-module functor from a `C`–`D`-bimodule category `M` to a
`C`–`E`-bimodule category `N`: a linear functor `F` from `M` to `N` that preserves small colimits,
with isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` that are natural in `c` and `m` and compatible with the
associators and the unitors of the two left actions. The right actions play no role.

See more: brochier-jordan-snyder-dualizability p.26
See more: brochier-jordan-snyder-dualizability p.53 -/
structure CocontinuousModuleFunctor (M : BimodCatB C D) (N : BimodCatB C E) where
  /-- The underlying functor. -/
  functor : M.carrier ⥤ N.carrier
  /-- The isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m`. -/
  [leftLinear : functor.LeftLinear C.carrier]
  /-- The functor is linear and preserves small colimits. -/
  isCocontinuousLinear : IsCocontinuousLinear k functor

namespace CocontinuousModuleFunctor

variable {M : BimodCatB C D} {N : BimodCatB C E}

/-- The isomorphisms `F (c ⊙ₗ m) ≅ c ⊙ₗ F m` of a cocontinuous module functor. -/
instance instLeftLinear (F : CocontinuousModuleFunctor M N) : F.functor.LeftLinear C.carrier :=
  F.leftLinear

end CocontinuousModuleFunctor

end Published5
