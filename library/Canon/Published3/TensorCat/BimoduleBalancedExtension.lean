/-
Extensions of balanced functors of bimodule categories along each other.
-/
import Canon.Published3.TensorCat.BimoduleBalancedComposition
import Canon.TensorCat.BalancedCategory

/-!
# Extensions of balanced functors of bimodule categories

The relative Deligne tensor product of two bimodule categories `M` and `N` is again a bimodule
category, with a universal balanced functor from `M × N`. Every balanced functor of bimodule
categories from `M × N` then extends to a bimodule functor on the product.

## Main definition

* `Published3.BimoduleBalancedFunctor.Extension U F`: an extension of `F` along `U`.
-/

namespace Published3.BimoduleBalancedFunctor

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.OplaxLeftLinear Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  [MonoidalRightAction C P] [BimoduleCategory A C P]
  {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction A Q]
  [MonoidalRightAction C Q] [BimoduleCategory A C Q]

/-- An **extension** of a balanced functor `F : M × N → Q` of bimodule categories along another one,
`U : M × N → P`: a bimodule functor `G : P ⥤ Q` with an isomorphism `G (U (m, n)) ≅ F (m, n)` of
balanced functors that also respects the isomorphisms by which the two sides commute with the outer
actions. If `U` is universal, this is the bimodule functor that corresponds to `F`.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
structure Extension (U : BimoduleBalancedFunctor k A B C M N P)
    (F : BimoduleBalancedFunctor k A B C M N Q) where
  /-- The bimodule functor `G`. -/
  functor : BimoduleFunctor k A C P Q
  /-- The isomorphism `G (U (m, n)) ≅ F (m, n)` of balanced functors. -/
  iso : (U.postcomp functor).toBalancedFunctor ≅ F.toBalancedFunctor
  iso_leftAction (a : A) (m : M) (n : N) :
    δₗ ((U.postcomp functor).functor.flip.obj n) a m ≫ a ⊴ₗ (iso.hom.natTrans.app m).app n =
      (iso.hom.natTrans.app (a ⊙ₗ m)).app n ≫ δₗ (F.functor.flip.obj n) a m
  iso_rightAction (m : M) (n : N) (c : C) :
    δᵣ ((U.postcomp functor).functor.obj m) n c ≫ (iso.hom.natTrans.app m).app n ⊵ᵣ c =
      (iso.hom.natTrans.app m).app (n ⊙ᵣ c) ≫ δᵣ (F.functor.obj m) n c

end Published3.BimoduleBalancedFunctor
