/-
Tests for the Deligne tensor product of bimodule categories along equivalences of the factors.
-/
import Canon.Published2.DeligneSwap.External
import Canon.Published2.ExternalProduct.OfEquivalence
import Canon.Published2.ExternalProduct.Regular.Sanity
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Tests for the Deligne tensor product along equivalences of the factors

The values, the case of identity functors, the compatibility with composition and with the exchange
of the factors, and the product of a bimodule category equivalent to `C` with vector spaces.
-/

namespace Published2.ExternalProduct.OfEquivalenceTest

open CategoryTheory MonoidalCategory TensorCat
open Functor.OplaxLeftLinear Functor.OplaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' M'' : FinBimodCat k A₁ B₁} {N N' N'' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}
  (X : FinBimodCat.ExternalProduct M N TA TB P)
  (F : BimoduleFunctor k A₁.carrier B₁.carrier M'.carrier M.carrier) [F.toFunctor.IsEquivalence]
  (G : BimoduleFunctor k A₂.carrier B₂.carrier N'.carrier N.carrier) [G.toFunctor.IsEquivalence]

omit F G in
private theorem ext {X Y : FinBimodCat.ExternalProduct M N TA TB P} (h : X.functor = Y.functor)
    (hl : HEq X.leftIso Y.leftIso) (hr : HEq X.rightIso Y.rightIso) : X = Y := by
  cases X
  cases Y
  cases h
  cases hl
  cases hr
  rfl

/-- Value. The product takes the value `F m ⊠ G n` at `(m, n)`. -/
theorem ofEquivalence_obj (m : M'.carrier) (n : N'.carrier) :
    ((ofEquivalence X F G).functor.obj m).obj n =
      (X.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n) :=
  rfl

instance : (BimoduleFunctor.id k A₁.carrier B₁.carrier M.carrier).toFunctor.IsEquivalence :=
  inferInstanceAs (𝟭 M.carrier).IsEquivalence

/-- Value. Along identity functors nothing changes. -/
theorem ofEquivalence_id : ofEquivalence X (BimoduleFunctor.id ..) (BimoduleFunctor.id ..) = X := by
  refine ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext a₁ a₂ m n
    ext1
    exact (congrArg (· ≫ _) ((Functor.uncurry.obj X.functor).map_id (a₁ ⊙ₗ m, a₂ ⊙ₗ n))).trans
      (Category.id_comp _)
  · funext m n b₁ b₂
    ext1
    exact (congrArg (· ≫ _) ((Functor.uncurry.obj X.functor).map_id (m ⊙ᵣ b₁, n ⊙ᵣ b₂))).trans
      (Category.id_comp _)

instance (F' : BimoduleFunctor k A₁.carrier B₁.carrier M''.carrier M'.carrier)
    [F'.toFunctor.IsEquivalence] : (F'.comp F).toFunctor.IsEquivalence :=
  inferInstanceAs (F'.toFunctor ⋙ F.toFunctor).IsEquivalence

/-- Property. One equivalence after the other is the same as their composite. -/
theorem ofEquivalence_comp
    (F' : BimoduleFunctor k A₁.carrier B₁.carrier M''.carrier M'.carrier)
    [F'.toFunctor.IsEquivalence]
    (G' : BimoduleFunctor k A₂.carrier B₂.carrier N''.carrier N'.carrier)
    [G'.toFunctor.IsEquivalence] :
    ofEquivalence (ofEquivalence X F G) F' G' = ofEquivalence X (F'.comp F) (G'.comp G) := by
  refine ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext a₁ a₂ m n
    ext1
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (map₂_comp X (F.toFunctor.map (δₗ F'.toFunctor a₁ m)) (G.toFunctor.map (δₗ G'.toFunctor a₂ n))
        (δₗ F.toFunctor a₁ _) (δₗ G.toFunctor a₂ _)))
  · funext m n b₁ b₂
    ext1
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
      (map₂_comp X (F.toFunctor.map (δᵣ F'.toFunctor m b₁)) (G.toFunctor.map (δᵣ G'.toFunctor n b₂))
        (δᵣ F.toFunctor _ b₁) (δᵣ G.toFunctor _ b₂)))

/-- Property. The exchange of the factors exchanges the two equivalences. -/
theorem external_ofEquivalence : DeligneSwap.external (ofEquivalence X F G) =
    ofEquivalence (DeligneSwap.external X) G F := by
  refine ext rfl (heq_of_eq ?_) (heq_of_eq ?_)
  · funext a₂ a₁ n m
    ext1
    exact congrArg (· ≫ _) ((X.functor.map _).naturality _).symm
  · funext n m b₂ b₁
    ext1
    exact congrArg (· ≫ _) ((X.functor.map _).naturality _).symm

/-- Example. A bimodule category which is equivalent to a finite tensor category `C`, as a bimodule
category, has with the category of vector spaces the product `C`. -/
theorem exists_product_vect {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)
    (M : FinBimodCat k C C)
    (F : BimoduleFunctor k C.carrier C.carrier M.carrier (FinBimodCat.regular C).carrier)
    [F.toFunctor.IsEquivalence] :
    ∃ U : FinTensorCat.Product C (FinTensorCat.vect k) C, U.IsRightUnit ∧
      Nonempty (FinBimodCat.ExternalProduct M (FinBimodCat.regular (FinTensorCat.vect k)) U U
        (FinBimodCat.regular C)) := by
  obtain ⟨U, hU, ⟨X⟩⟩ := RegularTest.exists_regular_vect C
  exact ⟨U, hU, ⟨ofEquivalence X F (BimoduleFunctor.id ..)⟩⟩

end Published2.ExternalProduct.OfEquivalenceTest
