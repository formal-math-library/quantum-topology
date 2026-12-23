/-
The Deligne–Kelly tensor product of finitely many linear categories.
-/
import Canon.Lemmas.Links2.MultilinearFunctors

/-!
# The tensor product of finitely many linear categories

The Deligne–Kelly tensor product of two locally presentable linear categories is universal among the
functors of two variables that are cocontinuous and linear in each variable.  The same property, for
functors of any number of variables, gives the tensor product of a finite family of categories at
once, for instance the tensor powers of one category.

## Main definition

* `Published2.DeligneKelly.IsTensorProduct k T`: the functor `T` of several variables exhibits its
  target as the tensor product of the categories of its variables.
-/

namespace Published2.DeligneKelly

open CategoryTheory CategoryTheory.Limits

universe u

/-- A functor `T` of the variables `x i` in the `k`-linear categories `C i`, with values in the
`k`-linear category `P`, exhibits `P` as the *Deligne–Kelly tensor product* of the `C i` when `P` is
locally presentable, `T` is cocontinuous and linear in each variable and, for every locally
presentable `k`-linear category `L`, composition with `T` is an equivalence from the category of
cocontinuous linear functors `P ⥤ L` to the category of the functors of the variables `x i` with
values in `L` that are cocontinuous and linear in each variable.

When all the `C i` are one category `A`, this says that `P` is a tensor power of `A`.

See more: bzbj-integrating-quantum-groups p.22
See more: brochier-jordan-snyder-dualizability p.22
Convention: any number of factors at once, where the sources have two; `k` is a commutative ring; both categories of functors have all natural transformations. -/
structure IsTensorProduct (k : Type u) [CommRing k] {I : Type} [DecidableEq I]
    {C : I → Type (u + 1)} [∀ i, Category.{u} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
    {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] (T : (∀ i, C i) ⥤ P) :
    Prop where
  /-- The target is locally presentable. -/
  isLocallyPresentable : IsLocallyPresentable.{u} P
  /-- The functor is cocontinuous and linear in each variable. -/
  isMultilinear : PrTensor.IsCocontinuousMultilinear k T
  /-- Composition with `T` is an equivalence, for each target. -/
  isEquivalence (L : Type (u + 1)) [Category.{u} L] [Preadditive L] [Linear k L]
    [IsLocallyPresentable.{u} L] : (composition k L T isMultilinear).IsEquivalence

end Published2.DeligneKelly
