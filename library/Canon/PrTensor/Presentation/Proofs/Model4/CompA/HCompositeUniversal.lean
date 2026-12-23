import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CodedBalanced
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.HCompositeBalance
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingBalanced

/-!
# Universality in the pairing of a horizontal composite

Over the edge the balanced functor of the pairing of a horizontal composite is the balanced
functor of the composite on codes, so it is a balanced Deligne–Kelly product over the code of the
middle braided tensor category.

## Main results

* `BraidedDualizability.BrTensModel.isBalancedDeligneKellyProduct_hcompositePairing`.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.CentralAlg.leftAction PrTensor.CentralAlg.rightAction
  PrTensor.CenteredBimod.leftAction PrTensor.CenteredBimod.rightAction
  PrTensor.CentralAlg.Composite.monoidal bimoduleCategory Canon.prodLeftAction
  Canon.prodRightAction PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  decodedLeftAct decodedRightAct decodedBimod

variable {k : Type u} [Field k] {A₁ A₂ A₃ : PrTensor.BrTensCat k}
  {C₁ D₁ : PrTensor.CentralAlg A₁ A₂} {C₂ D₂ : PrTensor.CentralAlg A₂ A₃}
  {CC DD : PrTensor.CentralAlg A₁ A₃} {M : PrTensor.CenteredBimod C₁ D₁}
  {N : PrTensor.CenteredBimod C₂ D₂} {cC : PrTensor.CentralAlg.Composite C₁ C₂ CC}
  {cD : PrTensor.CentralAlg.Composite D₁ D₂ DD} {Q : PrTensor.CenteredBimod CC DD}
  (h : PrTensor.CenteredBimod.HComposite M N cC cD Q)

/-- The balanced functor of a horizontal composite, for the actions of the middle category
restricted along the central functors. -/
def middleBalanced :
    letI := Canon.restrictRightAction (rightForget D₁) M.carrier
    letI := Canon.restrictLeftAction (leftForget C₂) N.carrier
    Canon.BalancedFunctor k A₂.carrier M.carrier N.carrier Q.carrier :=
  hcompositeBalanced h

/-- The balanced functor of a horizontal composite is universal over the middle category. -/
theorem isBalancedDeligneKellyProduct_middleBalanced :
    letI := Canon.restrictRightAction (rightForget D₁) M.carrier
    letI := Canon.restrictLeftAction (leftForget C₂) N.carrier
    (middleBalanced h).IsBalancedDeligneKellyProduct :=
  isBalancedDeligneKellyProduct_hcompositeBalanced h

attribute [local instance] CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule CentredCollage.cellCocontinuous

/-- The inverted tensor constraint of a composite with forgetting half-braidings. -/
theorem forget_δ {X P : Type*} [Category X] [MonoidalCategory X] [Category P]
    [MonoidalCategory P]
    (G : X ⥤ Center P) [G.Monoidal] (a b : X) :
    δ (G ⋙ Center.forget P) a b = (Center.forget P).map (δ G a b) :=
  (Functor.OplaxMonoidal.comp_δ G (Center.forget P) a b).trans (Category.comp_id _)

/-- The inverted unit constraint of a composite with forgetting half-braidings. -/
theorem forget_η {X P : Type*} [Category X] [MonoidalCategory X] [Category P]
    [MonoidalCategory P]
    (G : X ⥤ Center P) [G.Monoidal] :
    η (G ⋙ Center.forget P) = (Center.forget P).map (η G) :=
  (Functor.OplaxMonoidal.comp_η G (Center.forget P)).trans (Category.comp_id _)

/-- On the edge of the code of a centered bimodule category the second category acts through its
coded restriction. -/
theorem centeredCollage_cellRightAction :
    (centeredCollage M).cellRightAction 0 1 (by decide) =
      Canon.restrictRightAction (codedRight D₁) (BimodCode M) := by
  refine eq_of_heq (rightAction_ext_of_heq rfl ?_ ?_ ?_ ?_ ?_)
  · rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · refine heq_of_eq (funext fun m ↦ funext fun a ↦ funext fun b ↦ Iso.ext ?_)
    change MonoidalRightActionStruct.actionHomRight (C := AlgCode D₁) (D := BimodCode M) m
        ((Center.forget (AlgCode D₁)).map (δ (codedRightCenter D₁) a b)) ≫
        (MonoidalRightAction.actionAssocIso (C := AlgCode D₁) (D := BimodCode M) m _ _).hom =
      MonoidalRightActionStruct.actionHomRight (C := AlgCode D₁) (D := BimodCode M) m
          (δ (codedRight D₁) a b) ≫
        (MonoidalRightAction.actionAssocIso (C := AlgCode D₁) (D := BimodCode M) m _ _).hom
    rw [forget_δ (codedRightCenter D₁) a b]
    rfl
  · refine heq_of_eq (funext fun m ↦ Iso.ext ?_)
    change MonoidalRightActionStruct.actionHomRight (C := AlgCode D₁) (D := BimodCode M) m
        ((Center.forget (AlgCode D₁)).map (η (codedRightCenter D₁))) ≫
        (MonoidalRightAction.actionUnitIso (C := AlgCode D₁) (D := BimodCode M) m).hom =
      MonoidalRightActionStruct.actionHomRight (C := AlgCode D₁) (D := BimodCode M) m
          (η (codedRight D₁)) ≫
        (MonoidalRightAction.actionUnitIso (C := AlgCode D₁) (D := BimodCode M) m).hom
    rw [forget_η (codedRightCenter D₁)]
    rfl

/-- On the edge of the code of a centered bimodule category the first category acts through its
coded restriction. -/
theorem centeredCollage_cellLeftAction :
    (centeredCollage N).cellLeftAction 0 1 (by decide) =
      Canon.restrictLeftAction (codedLeft C₂) (BimodCode N) := by
  refine eq_of_heq (leftAction_ext_of_heq rfl ?_ ?_ ?_ ?_ ?_)
  · rfl
  · exact HEq.rfl
  · exact HEq.rfl
  · refine heq_of_eq (funext fun a ↦ funext fun b ↦ funext fun m ↦ Iso.ext ?_)
    change MonoidalLeftActionStruct.actionHomLeft (C := AlgCode C₂) (D := BimodCode N)
        ((Center.forget (AlgCode C₂)).map (δ (codedLeftCenter C₂) a b)) m ≫
        (MonoidalLeftAction.actionAssocIso (C := AlgCode C₂) (D := BimodCode N) _ _ m).hom =
      MonoidalLeftActionStruct.actionHomLeft (C := AlgCode C₂) (D := BimodCode N)
          (δ (codedLeft C₂) a b) m ≫
        (MonoidalLeftAction.actionAssocIso (C := AlgCode C₂) (D := BimodCode N) _ _ m).hom
    rw [forget_δ (codedLeftCenter C₂) a b]
    rfl
  · refine heq_of_eq (funext fun m ↦ Iso.ext ?_)
    change MonoidalLeftActionStruct.actionHomLeft (C := AlgCode C₂) (D := BimodCode N)
        ((Center.forget (AlgCode C₂)).map (η (codedLeftCenter C₂))) m ≫
        (MonoidalLeftAction.actionUnitIso (C := AlgCode C₂) (D := BimodCode N) m).hom =
      MonoidalLeftActionStruct.actionHomLeft (C := AlgCode C₂) (D := BimodCode N)
          (η (codedLeft C₂)) m ≫
        (MonoidalLeftAction.actionUnitIso (C := AlgCode C₂) (D := BimodCode N) m).hom
    rw [forget_η (codedLeftCenter C₂)]
    rfl

/-- Currying a bifunctor on pairs between two functors of the factors and one of the target. -/
theorem curry_prod_uncurry {M' M N' N R R' : Type*} [Category M'] [Category M] [Category N']
    [Category N] [Category R] [Category R'] (F : M' ⥤ M) (G : N' ⥤ N) (B : M ⥤ N ⥤ R)
    (E : R ⥤ R') :
    Functor.curry.obj ((F.prod G ⋙ Functor.uncurry.obj B) ⋙ E) =
      (F ⋙ B ⋙ (Functor.whiskeringLeft N' N R).obj G) ⋙ (Functor.whiskeringRight N' R R').obj E :=
  CategoryTheory.Functor.ext
    (fun m ↦ CategoryTheory.Functor.ext (fun n ↦ rfl) fun n n' f ↦ by simp)
    fun m m' f ↦ by ext n; simp

/-- Over the edge the balanced functor of the pairing of a horizontal composite is a balanced
Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct_hcompositePairing :
    ((hcompositePairing h).balancedFunctor 0 1
      (by decide : (0 : Fin 2) ≤ 1)).toBalancedFunctor.IsBalancedDeligneKellyProduct := by
  let F := (TensorCatBimodule.decode (bimod M.toBimodCatB))
  let G := (TensorCatBimodule.decode (bimod N.toBimodCatB))
  let a := TensorCatBimodule.decodeEncodeIso (M := bimod M.toBimodCatB)
  let a' := TensorCatBimodule.encodeDecodeIso (bimod M.toBimodCatB)
  let b := TensorCatBimodule.decodeEncodeIso (M := bimod N.toBimodCatB)
  let b' := TensorCatBimodule.encodeDecodeIso (bimod N.toBimodCatB)
  have : F.toFunctor.IsEquivalence :=
    inferInstanceAs (TensorCatBimodule.codeEquivalence _).functor.IsEquivalence
  have : G.toFunctor.IsEquivalence :=
    inferInstanceAs (TensorCatBimodule.codeEquivalence _).functor.IsEquivalence
  let E : Canon.CocontinuousLinearFunctor k Q.carrier (BimodCode Q) :=
    ⟨(TensorCatBimodule.encode (bimod Q.toBimodCatB)).toFunctor,
      TensorCatBimodule.isCocontinuousLinear_encode _⟩
  have : E.obj.IsEquivalence :=
    inferInstanceAs (TensorCatBimodule.codeEquivalence (bimod Q.toBimodCatB)).inverse.IsEquivalence
  refine isBalancedDeligneKellyProduct_congr centeredCollage_cellRightAction.symm
    centeredCollage_cellLeftAction.symm
    (codedMiddle (middleBalanced h) (J := brDecode A₂) (J₁ := codedRight D₁) (J₂ := codedLeft C₂)
      (K₁ := algDecode D₁) (K₂ := algDecode C₂) (decodedRight D₁) (decodedLeft C₂)
      (F := F.toFunctor) inferInstance (TensorCatBimodule.isCocontinuousLinear_decode _)
      (G := G.toFunctor) inferInstance (TensorCatBimodule.isCocontinuousLinear_decode _) E)
    _ ?_ ?_
    (isBalancedDeligneKellyProduct_codedMiddle (middleBalanced h) (decodedRight D₁) (decodedLeft C₂)
      inferInstance (TensorCatBimodule.isCocontinuousLinear_decode _) inferInstance
      (TensorCatBimodule.isCocontinuousLinear_decode _) E
      (Q := (TensorCatBimodule.encode (bimod M.toBimodCatB)).toFunctor) inferInstance
      (TensorCatBimodule.isCocontinuousLinear_encode _)
      (S := (TensorCatBimodule.encode (bimod N.toBimodCatB)).toFunctor) inferInstance
      (TensorCatBimodule.isCocontinuousLinear_encode _)
      { hom := a.hom.toNatTrans
        inv := a.inv.toNatTrans
        hom_inv_id := congrArg Canon.BimoduleTransformation.toNatTrans a.hom_inv_id
        inv_hom_id := congrArg Canon.BimoduleTransformation.toNatTrans a.inv_hom_id }
      { hom := a'.hom.toNatTrans
        inv := a'.inv.toNatTrans
        hom_inv_id := congrArg Canon.BimoduleTransformation.toNatTrans a'.hom_inv_id
        inv_hom_id := congrArg Canon.BimoduleTransformation.toNatTrans a'.inv_hom_id }
      { hom := b.hom.toNatTrans
        inv := b.inv.toNatTrans
        hom_inv_id := congrArg Canon.BimoduleTransformation.toNatTrans b.hom_inv_id
        inv_hom_id := congrArg Canon.BimoduleTransformation.toNatTrans b.inv_hom_id }
      { hom := b'.hom.toNatTrans
        inv := b'.inv.toNatTrans
        hom_inv_id := congrArg Canon.BimoduleTransformation.toNatTrans b'.hom_inv_id
        inv_hom_id := congrArg Canon.BimoduleTransformation.toNatTrans b'.inv_hom_id }
      (fun m d ↦ (Category.assoc _ _ _).symm.trans
        ((a.hom.right_comm m d).trans (Category.comp_id _)))
      (fun m d ↦ (Category.assoc _ _ _).symm.trans
        ((a'.hom.right_comm m d).trans (Category.comp_id _)))
      (fun d n ↦ (Category.assoc _ _ _).symm.trans
        ((b.hom.left_comm d n).trans (Category.comp_id _)))
      (fun d n ↦ (Category.assoc _ _ _).symm.trans
        ((b'.hom.left_comm d n).trans (Category.comp_id _)))
      (isBalancedDeligneKellyProduct_middleBalanced h))
  · exact (curry_prod_uncurry F.toFunctor G.toFunctor h.functor.functor E.obj).symm
  · refine heq_of_eq (funext fun m ↦ funext fun b ↦ funext fun n ↦ Iso.ext ?_)
    refine Eq.trans ?_ (hcompositePairing_balance h m b n).symm
    rfl

end BraidedDualizability.BrTensModel

end
