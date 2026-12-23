/-
The relative Deligne tensor product, as the target of a universal balanced functor.
-/
import Canon.TensorCat.RelativeDeligne

/-!
# The relative Deligne tensor product of module categories

Let a monoidal category `T` act on a linear category `M` from the right and on a linear
category `N` from the left. The relative Deligne tensor product `M ⊠_T N` is a linear
category with a `T`-balanced functor `M × N → M ⊠_T N` that is universal: the balanced
functors from `M × N` to a linear category `L` are the right exact linear functors from
`M ⊠_T N` to `L`, by composition with it. So `M ⊠_T N` corepresents the balanced functors out
of `M × N`, and it is determined up to equivalence.

## Main definition

* `TensorCat.IsRelativeDeligneTensorProduct k B`: the balanced functor `B : M × N → P`
  exhibits `P` as the relative Deligne tensor product of `M` and `N`. The condition is that of
  `TensorCat.IsRelativeDeligneProduct`, the form the notion takes for Douglas, Schommer-Pries
  and Snyder, for whom a linear category is abelian; the tests of this file prove the two
  equivalent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

/-- The `T`-balanced functor `B : M × N → P` exhibits the `k`-linear category `P` as the
relative Deligne tensor product `M ⊠_T N` of the right `T`-module category `M` and the left
`T`-module category `N`: the category `P` is abelian and, for every `k`-linear abelian
category `L`, composition with `B` is an equivalence from the category of right exact
`k`-linear functors `P ⥤ L` to the category of `T`-balanced functors `M × N → L` and
`T`-balanced transformations.

The definition is given for any monoidal category `T` and any preadditive `k`-linear
categories `M` and `N`; the case of the source is that of a `k`-linear monoidal category `T`
and of abelian categories `M` and `N`.

Convention: a linear category of the source is here a `k`-linear abelian category, as it is for Douglas, Schommer-Pries and Snyder, so the product `P` is abelian and the test categories `L` range over the `k`-linear abelian categories in the universes of `P`.

See more: teleman-five-lectures-tft p.33
See more: dsps-dualizable-tensor-categories p.41
See more: dsps-dualizable-tensor-categories p.16
See more: dsps-dualizable-tensor-categories p.41 -/
def IsRelativeDeligneTensorProduct (k : Type w) [Field k] {T : Type u} [Category.{v} T]
    [MonoidalCategory T] {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction T M] {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction T N] {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
    (B : BalancedFunctor k T M N P) : Prop :=
  (∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›) ∧
    ∀ (L : Type u) [Category.{v} L] [Abelian L] [Linear k L],
      (B.postcompFunctor L).IsEquivalence

end TensorCat
