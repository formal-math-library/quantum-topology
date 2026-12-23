/-
Composition of balanced functors of bimodule categories with bimodule functors, on the target and in
the two variables.
-/
import Canon.Lemmas.Links3.TensorCat.BimodulePostcomp
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Published3.TensorCat.BimoduleBalancedFunctor
import Canon.TensorCat.BimoduleFunctor

/-!
# Composition of balanced functors of bimodule categories with bimodule functors

A balanced functor `M × N → P` of bimodule categories can be followed by a bimodule functor on `P`,
and restricted along bimodule functors into `M` and into `N`.  The first operation expresses the
universal property of the composite of two bimodule categories, the second makes the composite a
functor of the two.

## Main definitions

* `Published3.BimoduleBalancedFunctor.postcomp B H`: the balanced functor `(m, n) ↦ H (B (m, n))` of
  bimodule categories.
* `Published3.BimoduleBalancedFunctor.pullback B F G`: the balanced functor `(m, n) ↦ B (F m, G n)`
  of bimodule categories.
-/

namespace Published3.BimoduleBalancedFunctor

open CategoryTheory MonoidalCategory TensorCat

universe w v u

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  [MonoidalRightAction C P] [BimoduleCategory A C P]

section Postcomp

variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction A Q]
  [MonoidalRightAction C Q] [BimoduleCategory A C Q]

/-- The **composition** of a balanced functor `F : M × N → P` of bimodule categories with a bimodule
functor `H : P ⥤ Q`: the balanced functor `(m, n) ↦ H (F (m, n))` of bimodule categories.  Its
balancing is the image of that of `F`, and its isomorphisms for the outer actions are those of `F`
followed by those of `H`, such as `H (F (a ⊙ₗ m, n)) ≅ H (a ⊙ₗ F (m, n)) ≅ a ⊙ₗ H (F (m, n))`.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
noncomputable def postcomp (F : BimoduleBalancedFunctor k A B C M N P)
    (H : BimoduleFunctor k A C P Q) : BimoduleBalancedFunctor k A B C M N Q where
  toBalancedFunctor := F.toBalancedFunctor.postcomp H.toFunctor H.isRightExactLinear
  leftLinear n := leftLinearComp (F.functor.flip.obj n) H.toFunctor
  rightLinear m := rightLinearComp (F.functor.obj m) H.toFunctor
  isBimoduleBalanced := isBimoduleBalanced_postcomp F.toBalancedFunctor F.isBimoduleBalanced H

end Postcomp

section Pullback

variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M'] [MonoidalLeftAction A M']
  [MonoidalRightAction B M'] [BimoduleCategory A B M']
  {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction B N']
  [MonoidalRightAction C N'] [BimoduleCategory B C N']

/-- The **pullback** of a balanced functor `T : M × N → P` of bimodule categories along bimodule
functors `F : M' ⥤ M` and `G : N' ⥤ N`: the balanced functor `(m, n) ↦ T (F m, G n)` of bimodule
categories.  Its balancing is that of `T` between the isomorphisms by which `F` and `G` commute with
the actions of `B`, and its isomorphisms for the outer actions are those of `F` or `G` followed by
those of `T`, such as `T (F (a ⊙ₗ m), G n) ≅ T (a ⊙ₗ F m, G n) ≅ a ⊙ₗ T (F m, G n)`.

See more: standard notion (C. Douglas, C. Schommer-Pries, N. Snyder, The balanced tensor product of module
categories) -/
noncomputable def pullback (T : BimoduleBalancedFunctor k A B C M N P)
    (F : BimoduleFunctor k A B M' M) (G : BimoduleFunctor k B C N' N) :
    BimoduleBalancedFunctor k A B C M' N' P where
  toBalancedFunctor := PrTensorLemmas.restrictBalanced T.toBalancedFunctor F G
  leftLinear := PrTensorLemmas.restrictBalanced_leftLinear T.toBalancedFunctor F G
  rightLinear := PrTensorLemmas.restrictBalanced_rightLinear T.toBalancedFunctor F G
  isBimoduleBalanced :=
    PrTensorLemmas.restrictBalanced_isBimoduleBalanced T.toBalancedFunctor F G T.isBimoduleBalanced

end Pullback

end Published3.BimoduleBalancedFunctor
