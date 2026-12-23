/-
Tests for the composition of balanced functors of bimodule categories with bimodule functors.
-/
import Canon.Lemmas.TensorCat.InducedFunctorExistence
import Canon.Lemmas.TensorCat.PointedSkelBimodule
import Canon.Published3.TensorCat.ActionFunctor
import Canon.Published3.TensorCat.BalancedComposition
import Canon.Published3.TensorCat.BalancedPullback
import Canon.Published3.TensorCat.BimoduleBalancedComposition
import Canon.TensorCat.TC.Cells

/-!
# Tests for the composition of balanced functors of bimodule categories with bimodule functors

* The underlying balanced functors are the composition and the pullback of balanced functors
  (`postcomp_toBalancedFunctor`, `pullback_toBalancedFunctor`).
* Universal property: every balanced functor of bimodule categories is the universal one followed by
  a bimodule functor (`exists_postcomp_iso`).  Bimodule functors into the two factors therefore
  induce one of the products (`exists_inducedFunctor`).
* On the pointed category of the group `{1, -1}` over `ℚ` the identity functor commutes with the
  left action by the isomorphisms of scalar `χ c`, for every character `χ`.  Composition and
  pullback along these bimodule functors give different results (`injective_postcomp`,
  `injective_pullback`), which differ only in the isomorphisms for the outer action. -/

namespace Published3.BimoduleBalancedCompositionSanity

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Link

variable {k : Type w} [Field k] {A B C : Type u} [Category.{v} A] [MonoidalCategory A]
  [Category.{v} B] [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
  [MonoidalRightAction B M] [BimoduleCategory A B M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [MonoidalRightAction C N] [BimoduleCategory B C N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
  [MonoidalRightAction C P] [BimoduleCategory A C P]

/-- The composition of the underlying balanced functor. -/
theorem postcomp_toBalancedFunctor {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q]
    [MonoidalLeftAction A Q] [MonoidalRightAction C Q] [BimoduleCategory A C Q]
    (F : BimoduleBalancedFunctor k A B C M N P) (H : BimoduleFunctor k A C P Q) :
    (F.postcomp H).toBalancedFunctor =
      ((balancedComposition k B M N P Q).obj F.toBalancedFunctor).obj
        ⟨H.toFunctor, H.isRightExactLinear⟩ :=
  rfl

/-- The pullback of the underlying balanced functor. -/
theorem pullback_toBalancedFunctor {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
    [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M'] {N' : Type u}
    [Category.{v} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction B N']
    [MonoidalRightAction C N'] [BimoduleCategory B C N']
    (T : BimoduleBalancedFunctor k A B C M N P) (F : BimoduleFunctor k A B M' M)
    (G : BimoduleFunctor k B C N' N) :
    (T.pullback F G).toBalancedFunctor =
      balancedPullback T.toBalancedFunctor F.toFunctor F.isRightExactLinear G.toFunctor
        G.isRightExactLinear :=
  rfl

end Link

section Universal

variable {k : Type w} [Field k] {A B C : FinTensorCat.{w, v, u} k} {M M' : FinBimodCat k A B}
  {N N' : FinBimodCat k B C} {P P' : FinBimodCat k A C}

/-- The universal property: a balanced functor of finite bimodule categories is the universal one
followed by a bimodule functor, up to an isomorphism of balanced functors that commutes with the
isomorphisms for the outer actions. -/
theorem exists_postcomp_iso
    (U : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier P.carrier)
    (hU : IsRelativeDeligneProduct k U.toBalancedFunctor)
    (F : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier P'.carrier) :
    ∃ (H : BimoduleFunctor k A.carrier C.carrier P.carrier P'.carrier)
      (e : (U.postcomp H).toBalancedFunctor ≅ F.toBalancedFunctor),
      (∀ (a : A.carrier) (m : M.carrier) (n : N.carrier),
        δₗ ((U.postcomp H).functor.flip.obj n) a m ≫ a ⊴ₗ (e.hom.natTrans.app m).app n =
          (e.hom.natTrans.app (a ⊙ₗ m)).app n ≫ δₗ (F.functor.flip.obj n) a m) ∧
        ∀ (m : M.carrier) (n : N.carrier) (c : C.carrier),
          δᵣ ((U.postcomp H).functor.obj m) n c ≫ (e.hom.natTrans.app m).app n ⊵ᵣ c =
            (e.hom.natTrans.app m).app (n ⊙ᵣ c) ≫ δᵣ (F.functor.obj m) n c := by
  obtain ⟨H, e, ⟨he₁, he₂, he₃⟩, hl, hr⟩ := hU.exists_bimoduleFunctor_isBalancedComparison
    P'.isFiniteAbelian.abelian U.isBimoduleBalanced F.isBimoduleBalanced P.leftAction_bilinear.1
    P.rightAction_bilinear.1 P'.leftAction_bilinear.1 P'.rightAction_bilinear.1
  refine ⟨H, BalancedFunctor.isoMk
    (NatIso.ofComponents (fun m => NatIso.ofComponents (e m) fun g => he₂ m g) fun f => ?_)
    fun m b n => he₃ m b n, fun a m n => ?_, fun m n c => ?_⟩
  · ext n
    exact he₁ f n
  · exact (Category.assoc _ _ _).trans (hl a m n)
  · exact (Category.assoc _ _ _).trans (hr m n c)

/-- Functoriality of the product: bimodule functors `M ⥤ M'` and `N ⥤ N'` induce a bimodule functor
from a product of `M` and `N` to every target of a balanced functor on `M'` and `N'`. -/
theorem exists_inducedFunctor
    (U : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M.carrier N.carrier P.carrier)
    (hU : IsRelativeDeligneProduct k U.toBalancedFunctor)
    (T : BimoduleBalancedFunctor k A.carrier B.carrier C.carrier M'.carrier N'.carrier P'.carrier)
    (F : BimoduleFunctor k A.carrier B.carrier M.carrier M'.carrier)
    (G : BimoduleFunctor k B.carrier C.carrier N.carrier N'.carrier) :
    ∃ H : BimoduleFunctor k A.carrier C.carrier P.carrier P'.carrier,
      Nonempty ((U.postcomp H).toBalancedFunctor ≅ (T.pullback F G).toBalancedFunctor) :=
  let ⟨H, e, _⟩ := exists_postcomp_iso U hU (T.pullback F G)
  ⟨H, ⟨e⟩⟩

end Universal

section Pointed

open PointedSkel

theorem injective_postcomp :
    Function.Injective fun χ : ℤˣ →* ℚˣ =>
      (bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (isRightExactBilinear_rightAction ℚ ℤˣ)).postcomp (twistedId χ) := by
  intro χ χ' h
  ext g
  have h' := congrArg (fun F => ((F.leftLinear ⟨1⟩).δₗ ⟨g⟩ ⟨1⟩).1) h
  change 1 * ((χ g : ℚˣ) : ℚ) = 1 * ((χ' g : ℚˣ) : ℚ) at h'
  simpa using h'

theorem injective_pullback :
    Function.Injective fun χ : ℤˣ →* ℚˣ =>
      (bimoduleBalancedRightAction ℚ (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ) (PointedSkel ℚ ℤˣ)
        (isRightExactBilinear_rightAction ℚ ℤˣ)).pullback (twistedId χ) (twistedId 1) := by
  intro χ χ' h
  ext g
  have h' := congrArg (fun F => ((F.leftLinear ⟨1⟩).δₗ ⟨g⟩ ⟨1⟩).1) h
  change ((χ g : ℚˣ) : ℚ) * 1 = ((χ' g : ℚˣ) : ℚ) * 1 at h'
  simpa using h'

end Pointed

end Published3.BimoduleBalancedCompositionSanity
