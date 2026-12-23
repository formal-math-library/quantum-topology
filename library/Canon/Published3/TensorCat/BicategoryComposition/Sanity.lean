/-
Tests for composition in a linear bicategory as a balanced functor.
-/
import Canon.Lemmas.Links3.TensorCat.VectorSpaceDelooping
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.Published3.TensorCat.BicategoryComposition
import Canon.TensorCat.RelativeDeligneKelly

/-!
# Tests for composition in a linear bicategory

* Composition with the endomorphisms of the source is universal among balanced functors: it is the
  unit law `C ⊠_C N ≃ N`.
* For vector spaces, composed by the tensor product, dimensions multiply.
-/

namespace Published3.BicategoryCompositionSanity

open CategoryTheory Bicategory Limits MonoidalCategory TensorCat
open Links.VectorSpaceDelooping

universe w₁ w v u

attribute [local instance] homLeftAction homRightAction preadditive linear

/-- Composition with the endomorphisms of the source exhibits the category of morphisms `b ⟶ c` as
the relative tensor product of `b ⟶ b` and `b ⟶ c` over `b ⟶ b`. -/
theorem isRelativeDeligneKellyProduct_self (k : Type w₁) [Field k] {B : Type u} [Bicategory.{w, v} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [BicategoryLinear k B]
    (b c : B) [HasFiniteColimits (b ⟶ c)] [∀ f : b ⟶ b, PreservesFiniteColimits (precomp c f)]
    [∀ g : b ⟶ c, PreservesFiniteColimits (postcomp b g)] :
    IsRelativeDeligneKellyProduct k (bicategoryComposition k b b c) :=
  ⟨inferInstance, fun _ _ _ _ _ => BalancedFunctor.ofLeftAction_postcompFunctor_isEquivalence
    (bicategoryComposition k b b c).isRightExactBilinear⟩

/-- In the bicategory with one object of vector spaces, the dimension of a composite is the product
of the dimensions. -/
theorem finrank_composition (k : Type u) [Field k]
    (V W : MonoidalSingleObj.star (ModuleCat.{u} k) ⟶ MonoidalSingleObj.star (ModuleCat.{u} k)) :
    Module.finrank k ((MonoidalSingleObj.endMonoidalStarFunctor (ModuleCat.{u} k)).obj
      (((bicategoryComposition k _ _ _).functor.obj V).obj W)) =
      Module.finrank k ((MonoidalSingleObj.endMonoidalStarFunctor (ModuleCat.{u} k)).obj V) *
        Module.finrank k ((MonoidalSingleObj.endMonoidalStarFunctor (ModuleCat.{u} k)).obj W) :=
  finrank_tensorObj k V W

end Published3.BicategoryCompositionSanity
