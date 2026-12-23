/-
The functor on a relative Deligne–Kelly tensor product that a balanced functor induces.
-/
import Canon.PrTensor.RelativeProduct

/-!
# Extension of a balanced functor to the relative tensor product

Functors out of a relative Deligne–Kelly tensor product `M ⊠_A N` are given by balanced functors out
of `M × N`: evaluation functors, multiplication functors and the like are said to be *induced* by
their values on the objects `m ⊠ n`.  This file has the relation between the two.

## Main definition

* `Published3.BalancedExtension P F`: a cocontinuous linear functor on the relative tensor product
  `P` with an isomorphism, on the objects `m ⊠ n`, to the balanced functor `F`.
-/

namespace Published3

open CategoryTheory MonoidalCategory PrTensor TensorCat

universe u

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]

/-- An **extension** of an `A`-balanced functor `F : M × N → E` to the relative Deligne–Kelly tensor
product `P = M ⊠_A N`, that is the functor on `M ⊠_A N` *induced* by `F`: a cocontinuous `k`-linear
functor `G : M ⊠_A N ⥤ E` with isomorphisms `G (m ⊠ n) ≅ F (m, n)`, natural in `m` and `n` and
compatible with the balancings of `(m, n) ↦ m ⊠ n` and of `F`.

When `E` is locally presentable, `F` has an extension exactly when it is cocontinuous and `k`-linear
in each variable, and the extension is unique up to one isomorphism.

See more: standard notion (the functor on a relative tensor product that a balanced functor induces) -/
structure BalancedExtension (P : RelativeDeligneKellyProduct k A M N) {E : Type (u + 1)}
    [Category.{u} E] [Preadditive E] [Linear k E] (F : BalancedFunctor k A M N E) where
  /-- The functor on `M ⊠_A N`. -/
  functor : P.carrier ⥤ E
  /-- The functor is `k`-linear and preserves small colimits. -/
  isCocontinuousLinear : IsCocontinuousLinear k functor
  /-- On the objects `m ⊠ n` the functor is the balanced functor `F`. -/
  iso : P.functor.postcomp functor isCocontinuousLinear.isRightExactLinear ≅ F

end Published3
