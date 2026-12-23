import Canon.BraidedDualizability.Base.Proofs.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BalancedRestriction
import Canon.PrTensor.Presentation.Proofs.Model.CellComposite
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.RestrictedLeft

/-!
# Universal balanced functors on codes

Let two modules be acted on by the category in the middle through monoidal functors to the
categories that act on them. A balanced Deligne–Kelly product over the middle remains one on
codes: over the code of the middle, on equivalent modules, into an equivalent target, the
comparisons being those of the decodings.

## Main definitions

* `BraidedDualizability.BrTensModel.restrictAlong`: a balanced functor over a category mapping to
  the middle, for the actions through the composite functors.
* `BraidedDualizability.BrTensModel.codedMiddle`: the balanced functor on codes.

## Main results

* `BraidedDualizability.BrTensModel.isBalancedDeligneKellyProduct_codedMiddle`: it is universal
  if the original one is.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open scoped MonoidalLeftAction MonoidalRightAction
open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

section Twice

variable {A D C : Type (u + 1)} [Category.{u} A] [MonoidalCategory A] [Category.{u} D]
  [MonoidalCategory D] [Category.{u} C] [MonoidalCategory C] {M : Type (u + 1)} [Category.{u} M]
  (J : A ⥤ D) [J.Monoidal] (P : D ⥤ C) [P.Monoidal]

/-- The associator of the twice restricted right action. -/
theorem restrictAssoc_hom [MonoidalRightAction C M] (m : M) (a b : A) :
    (letI := restrictRightAction P M; letI := restrictRightAction J M;
      (MonoidalRightAction.actionAssocIso m a b).hom) =
      (letI := restrictRightAction (J ⋙ P) M;
        (MonoidalRightAction.actionAssocIso m a b).hom) := by
  change m ⊴ᵣ P.map (δ J a b) ≫ m ⊴ᵣ δ P _ _ ≫ _ = m ⊴ᵣ δ (J ⋙ P) a b ≫ _
  rw [Functor.OplaxMonoidal.comp_δ, MonoidalRightAction.actionHomRight_comp, Category.assoc]
  rfl

/-- The unitor of the twice restricted right action. -/
theorem restrictUnit_hom [MonoidalRightAction C M] (m : M) :
    (letI := restrictRightAction P M; letI := restrictRightAction J M;
      (MonoidalRightAction.actionUnitIso (C := A) m).hom) =
      (letI := restrictRightAction (J ⋙ P) M;
        (MonoidalRightAction.actionUnitIso (C := A) m).hom) := by
  change m ⊴ᵣ P.map (η J) ≫ m ⊴ᵣ η P ≫ _ = m ⊴ᵣ η (J ⋙ P) ≫ _
  rw [Functor.OplaxMonoidal.comp_η, MonoidalRightAction.actionHomRight_comp, Category.assoc]

/-- The associator of the twice restricted left action. -/
theorem restrictLeftAssoc_hom [MonoidalLeftAction C M] (a b : A) (m : M) :
    (letI := restrictLeftAction P M; letI := restrictLeftAction J M;
      (MonoidalLeftAction.actionAssocIso a b m).hom) =
      (letI := restrictLeftAction (J ⋙ P) M;
        (MonoidalLeftAction.actionAssocIso a b m).hom) := by
  change P.map (δ J a b) ⊵ₗ m ≫ δ P _ _ ⊵ₗ m ≫ _ = δ (J ⋙ P) a b ⊵ₗ m ≫ _
  rw [Functor.OplaxMonoidal.comp_δ, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  rfl

/-- The unitor of the twice restricted left action. -/
theorem restrictLeftUnit_hom [MonoidalLeftAction C M] (m : M) :
    (letI := restrictLeftAction P M; letI := restrictLeftAction J M;
      (MonoidalLeftAction.actionUnitIso (C := A) m).hom) =
      (letI := restrictLeftAction (J ⋙ P) M;
        (MonoidalLeftAction.actionUnitIso (C := A) m).hom) := by
  change P.map (η J) ⊵ₗ m ≫ η P ⊵ₗ m ≫ _ = η (J ⋙ P) ⊵ₗ m ≫ _
  rw [Functor.OplaxMonoidal.comp_η, MonoidalLeftAction.comp_actionHomLeft, Category.assoc]

/-- Restricting a right action twice is restricting it along the composite. -/
theorem restrictRightAction_comp [MonoidalRightAction C M] :
    (letI := restrictRightAction P M; restrictRightAction J M) =
      restrictRightAction (J ⋙ P) M := by
  exact eq_of_heq (rightAction_ext_of_heq rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun m ↦ funext fun a ↦ funext fun b ↦
      Iso.ext (restrictAssoc_hom J P m a b)))
    (heq_of_eq (funext fun m ↦ Iso.ext (restrictUnit_hom J P m))))

/-- Restricting a left action twice is restricting it along the composite. -/
theorem restrictLeftAction_comp [MonoidalLeftAction C M] :
    (letI := restrictLeftAction P M; restrictLeftAction J M) =
      restrictLeftAction (J ⋙ P) M := by
  exact eq_of_heq (leftAction_ext_of_heq rfl rfl HEq.rfl HEq.rfl
    (heq_of_eq (funext fun a ↦ funext fun b ↦ funext fun m ↦
      Iso.ext (restrictLeftAssoc_hom J P a b m)))
    (heq_of_eq (funext fun m ↦ Iso.ext (restrictLeftUnit_hom J P m))))

end Twice

variable {k : Type u} [Field k]
  {D' D : Type (u + 1)} [Category.{u} D'] [MonoidalCategory D'] [Category.{u} D]
  [MonoidalCategory D] (J : D' ⥤ D) [J.Monoidal]
  {C₁ C₂ : Type (u + 1)} [Category.{u} C₁] [MonoidalCategory C₁] [Category.{u} C₂]
  [MonoidalCategory C₂] {P₁ : D ⥤ C₁} [P₁.Monoidal] {P₂ : D ⥤ C₂} [P₂.Monoidal]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C₁ M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C₂ N]
  {R : Type (u + 1)} [Category.{u} R] [Preadditive R] [Linear k R]
  (B : letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
    BalancedFunctor k D M N R)

/-- A balanced functor over the middle, over a category that maps to it, for the actions through
the composite functors. -/
def restrictAlong :
    letI := restrictRightAction (J ⋙ P₁) M
    letI := restrictLeftAction (J ⋙ P₂) N
    BalancedFunctor k D' M N R :=
  letI := restrictRightAction (J ⋙ P₁) M
  letI := restrictLeftAction (J ⋙ P₂) N
  { toFunctor := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N; B.toFunctor
    rightExactLinear_left := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      B.rightExactLinear_left
    rightExactLinear_right := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      B.rightExactLinear_right
    balance := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      letI := restrictRightAction J M; letI := restrictLeftAction J N
      (B.restrict J).balance
    balance_naturality_left := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      letI := restrictRightAction J M; letI := restrictLeftAction J N
      (B.restrict J).balance_naturality_left
    balance_naturality_middle := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      letI := restrictRightAction J M; letI := restrictLeftAction J N
      (B.restrict J).balance_naturality_middle
    balance_naturality_right := letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      letI := restrictRightAction J M; letI := restrictLeftAction J N
      (B.restrict J).balance_naturality_right
    pentagon := fun m c c' n ↦ by
      have h := (letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N;
        letI := restrictRightAction J M; letI := restrictLeftAction J N;
        (B.restrict J).pentagon m c c' n)
      rw [← restrictAssoc_hom J P₁, ← restrictLeftAssoc_hom J P₂]
      exact h
    triangle := fun m n ↦ by
      have h := (letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N;
        letI := restrictRightAction J M; letI := restrictLeftAction J N;
        (B.restrict J).triangle m n)
      rw [← restrictUnit_hom J P₁, ← restrictLeftUnit_hom J P₂]
      exact h }

/-- Along a monoidal equivalence universality is kept. -/
theorem isBalancedDeligneKellyProduct_restrictAlong [J.IsEquivalence]
    (hB : letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      B.IsBalancedDeligneKellyProduct) :
    letI := restrictRightAction (J ⋙ P₁) M
    letI := restrictLeftAction (J ⋙ P₂) N
    (restrictAlong J B).IsBalancedDeligneKellyProduct :=
  isBalancedDeligneKellyProduct_congr (restrictRightAction_comp J P₁)
    (restrictLeftAction_comp J P₂)
    (letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N; B.restrict J)
    (restrictAlong J B) rfl HEq.rfl
    (letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      isBalancedDeligneKellyProduct_restrict J hB)

variable {J}
  {C₁' C₂' : Type (u + 1)} [Category.{u} C₁'] [MonoidalCategory C₁'] [Category.{u} C₂']
  [MonoidalCategory C₂'] {K₁ : C₁' ⥤ C₁} [K₁.Monoidal] {K₂ : C₂' ⥤ C₂} [K₂.Monoidal]
  {J₁ : D' ⥤ C₁'} [J₁.Monoidal] {J₂ : D' ⥤ C₂'} [J₂.Monoidal]
  {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M'] [MonoidalRightAction C₁' M']
  {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N'] [MonoidalLeftAction C₂' N']
  {R' : Type (u + 1)} [Category.{u} R'] [Preadditive R'] [Linear k R']
  (θ₁ : J₁ ⋙ K₁ ≅ J ⋙ P₁) [NatTrans.IsMonoidal θ₁.hom]
  (θ₂ : J₂ ⋙ K₂ ≅ J ⋙ P₂) [NatTrans.IsMonoidal θ₂.hom]
  {F : M' ⥤ M} (hF : letI := restrictRightAction K₁ M; F.RightLinear C₁')
  (cF : IsCocontinuousLinear k F)
  {G : N' ⥤ N} (hG : letI := restrictLeftAction K₂ N; G.LeftLinear C₂')
  (cG : IsCocontinuousLinear k G)
  (E : CocontinuousLinearFunctor k R R')

/-- A balanced functor on codes: decode, balance, encode. -/
def codedMiddle :
    letI := restrictRightAction J₁ M'
    letI := restrictLeftAction J₂ N'
    BalancedFunctor k D' M' N' R' :=
  letI := restrictRightAction J₁ M'
  letI := restrictLeftAction J₂ N'
  letI := restrictRightAction (J ⋙ P₁) M
  letI := restrictLeftAction (J ⋙ P₂) N
  letI := rightLinearAlong θ₁ F hF
  letI := leftLinearAlong θ₂ G hG
  ((restrictAlong J B).pullback F G (cF.isRightExactLinear k)
    (cG.isRightExactLinear k)).postcompObj (BalancedFunctor.rightExactOfCocontinuous E)

/-- A balanced Deligne–Kelly product stays one on codes. -/
theorem isBalancedDeligneKellyProduct_codedMiddle [J.IsEquivalence] [F.IsEquivalence]
    [G.IsEquivalence] [IsLocallyPresentable.{u} R'] [E.obj.IsEquivalence]
    {Q : M ⥤ M'} (hQ : letI := restrictRightAction K₁ M; Q.RightLinear C₁')
    (cQ : IsCocontinuousLinear k Q) {S : N ⥤ N'}
    (hS : letI := restrictLeftAction K₂ N; S.LeftLinear C₂') (cS : IsCocontinuousLinear k S)
    (τ : F ⋙ Q ≅ 𝟭 M') (τ' : Q ⋙ F ≅ 𝟭 M) (σ : G ⋙ S ≅ 𝟭 N') (σ' : S ⋙ G ≅ 𝟭 N)
    (hτ : letI := restrictRightAction K₁ M; letI := hF; letI := hQ
      ∀ m (c : C₁'), μᵣ Q (F.obj m) c ≫ Q.map (μᵣ F m c) ≫ τ.hom.app (m ⊙ᵣ c) =
        τ.hom.app m ⊵ᵣ c)
    (hτ' : letI := restrictRightAction K₁ M; letI := hF; letI := hQ
      ∀ x (c : C₁'), μᵣ F (Q.obj x) c ≫ F.map (μᵣ Q x c) ≫ τ'.hom.app (x ⊙ᵣ c) =
        τ'.hom.app x ⊵ᵣ c)
    (hσ : letI := restrictLeftAction K₂ N; letI := hG; letI := hS
      ∀ (c : C₂') n, μₗ S c (G.obj n) ≫ S.map (μₗ G c n) ≫ σ.hom.app (c ⊙ₗ n) =
        c ⊴ₗ σ.hom.app n)
    (hσ' : letI := restrictLeftAction K₂ N; letI := hG; letI := hS
      ∀ (c : C₂') x, μₗ G c (S.obj x) ≫ G.map (μₗ S c x) ≫ σ'.hom.app (c ⊙ₗ x) =
        c ⊴ₗ σ'.hom.app x)
    (hB : letI := restrictRightAction P₁ M; letI := restrictLeftAction P₂ N
      B.IsBalancedDeligneKellyProduct) :
    letI := restrictRightAction J₁ M'
    letI := restrictLeftAction J₂ N'
    (codedMiddle B θ₁ θ₂ hF cF hG cG E).IsBalancedDeligneKellyProduct := by
  let _ := restrictRightAction J₁ M'
  let _ := restrictLeftAction J₂ N'
  let _ := restrictRightAction (J ⋙ P₁) M
  let _ := restrictLeftAction (J ⋙ P₂) N
  let _ := rightLinearAlong θ₁ F hF
  let _ := rightLinearBack θ₁ Q hQ
  let _ := leftLinearAlong θ₂ G hG
  let _ := leftLinearBack θ₂ S hS
  exact (isBalancedDeligneKellyProduct_pullback (D := D') F Q G S cF cQ cG cS τ τ' σ σ'
    (rightLinearAlong_unit θ₁ F Q hF hQ τ hτ) (rightLinearAlong_counit θ₁ F Q hF hQ τ' hτ')
    (leftLinearAlong_unit θ₂ G S hG hS σ hσ) (leftLinearAlong_counit θ₂ G S hG hS σ' hσ')
    (isBalancedDeligneKellyProduct_restrictAlong J B hB)).postcompObj E

end BraidedDualizability.BrTensModel

end
