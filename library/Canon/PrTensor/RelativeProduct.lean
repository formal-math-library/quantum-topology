/-
The relative Deligne–Kelly tensor product of two module categories, as a category together with
its universal balanced functor.
-/
import Canon.PrTensor.Bimodule

/-!
# The relative Deligne–Kelly tensor product as a datum

* `PrTensor.RelativeDeligneKellyProduct k A M N`: a relative (balanced) Deligne–Kelly tensor
  product `M ⊠_A N` of a right module category `M` and a left module category `N` over `A`:
  a category together with a universal cocontinuous `A`-balanced functor from `M × N`. The
  universal property is `PrTensor.IsRelativeDeligneKellyProduct`, which carries the unit laws
  and the uniqueness; this file bundles the category with the functor.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

universe u

/-- A relative (balanced) Deligne–Kelly tensor product of a right `A`-module category `M` and
a left `A`-module category `N`: a `k`-linear category `carrier`, written `M ⊠_A N`, and an
`A`-balanced functor `functor` from `M × N` to it, which is universal: the category is locally
presentable, the functor is cocontinuous and linear in each variable, and for every locally
presentable `k`-linear category `E`, composition with the functor is an equivalence from the
category of cocontinuous linear functors `M ⊠_A N ⥤ E`, with all natural transformations, to
the category of cocontinuous `A`-balanced functors `M × N → E`, with all balanced
transformations.

The source takes `A` a tensor category and `M`, `N` module categories in the presentable
setting; here `A` is any monoidal category acting on `k`-linear categories `M` and `N`, and
`k` is any field.

Convention: balanced functors are given on the product `M × N` in curried form, which for functors cocontinuous and linear in each variable is the same as a functor out of the Deligne–Kelly product of `M` and `N`.

See more: brochier-jordan-snyder-dualizability p.26
See more: brochier-jordan-snyder-dualizability p.26 -/
structure RelativeDeligneKellyProduct (k : Type u) [Field k] (A : Type (u + 1))
    [Category.{u} A] [MonoidalCategory A] (M : Type (u + 1)) [Category.{u} M] [Preadditive M]
    [Linear k M] [MonoidalRightAction A M] (N : Type (u + 1)) [Category.{u} N] [Preadditive N]
    [Linear k N] [MonoidalLeftAction A N] where
  /-- The category `M ⊠_A N`. -/
  carrier : Type (u + 1)
  [category : Category.{u} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear k carrier]
  /-- The balanced functor `(m, n) ↦ m ⊠_A n`. -/
  functor : TensorCat.BalancedFunctor k A M N carrier
  /-- The balanced functor is universal among cocontinuous balanced functors. -/
  isUniversal : IsRelativeDeligneKellyProduct k functor

namespace RelativeDeligneKellyProduct

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]

instance instCategory (P : RelativeDeligneKellyProduct k A M N) : Category.{u} P.carrier :=
  P.category

instance instPreadditive (P : RelativeDeligneKellyProduct k A M N) : Preadditive P.carrier :=
  P.preadditive

instance instLinear (P : RelativeDeligneKellyProduct k A M N) : Linear k P.carrier :=
  P.linear

end RelativeDeligneKellyProduct

end PrTensor
