/-
The relative Deligne–Kelly tensor product of a right and a left module category.
-/
import Canon.TensorCat.RelativeDeligne
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits

/-!
# The relative Deligne–Kelly tensor product

Let `k` be a field. The `k`-linear categories with finite colimits, their right exact linear
functors and the natural transformations between these form a 2-category (`Cat_ℂ` for
`k = ℂ`). For a tensor category `C` in it, a right `C`-module category `M` and a left
`C`-module category `N`, the relative Deligne–Kelly tensor product `M ⊠_C N` is a linear
category `P` with finite colimits and a `C`-balanced functor `M × N → P`, right exact and
linear in each variable, such that for every linear category `L` with finite colimits
composition with it is an equivalence from the category of right exact linear functors
`P ⥤ L` to the category of `C`-balanced functors `M × N → L` and balanced transformations.
This property determines `P` up to equivalence; `TensorCat.IsRelativeDeligneKellyProduct`
states it, and no construction of `P` is chosen.

Balanced functors and balanced transformations are `TensorCat.BalancedFunctor` and its
morphisms; composition with a balanced functor is `TensorCat.BalancedFunctor.postcompFunctor`.
The same universal property among abelian categories is `TensorCat.IsRelativeDeligneProduct`.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

/-- A `C`-balanced functor `B : M × N → P` exhibits `P` as a relative Deligne–Kelly tensor
product `M ⊠_C N` of the right `C`-module category `M` and the left `C`-module category `N`:
the `k`-linear category `P` has finite colimits and, for every `k`-linear category `L` with
finite colimits, composition with `B` is an equivalence from the category of right exact
linear functors `P ⥤ L` and their natural transformations to the category of `C`-balanced
functors `M × N → L`, right exact and linear in each variable, and their balanced natural
transformations.

Convention: functors out of `M ⊠ N` are given as functors of two variables, right exact and linear in each, so no product `M ⊠ N` is chosen; any field `k` (source: `ℂ`); `C`, `M`, `N` and the actions are arbitrary (source: in `Cat_ℂ`); `L` lies in the universes of `P`.

See more: freed-teleman-gapped-boundary-3d p.5 -/
structure IsRelativeDeligneKellyProduct (k : Type w) [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction C M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction C N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (B : BalancedFunctor k C M N P) : Prop where
  /-- The category `P` has finite colimits. -/
  hasFiniteColimits : HasFiniteColimits P
  /-- Composition with `B` is an equivalence onto balanced functors, for each target with
  finite colimits. -/
  isEquivalence (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L]
    [HasFiniteColimits L] : (B.postcompFunctor L).IsEquivalence

end TensorCat
