import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CodedBalanced
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeBalance
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.PairingBalanced
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.SelfLinear

/-!
# The pairing of a composite of central algebras is universal on the point

On the point the balanced functor of the pairing of a composite of central algebras is the
balanced functor of the composite on codes, so it is a balanced Deligne–Kelly product over the
code of the middle braided tensor category.

## Main results

* `BraidedDualizability.BrTensModel.isBalancedDeligneKellyProduct_compositePairing`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Canon Canon.Bridge.PrTensorCells
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal
  PrTensor.CentralAlg.Composite.monoidal MonoidalCategory.selfLeftAction
  MonoidalCategory.selRightfAction CentredCollage.cellLeftAction CentredCollage.cellRightAction
  CentredCollage.cellBimodule

variable {k : Type u} [Field k]

/-- Decoding the comparison of decoding and encoding is that of encoding and decoding. -/
theorem decode_decodeEncodeIso (S : Canon.TensorCat.{u, u, u + 1} k)
    (c : (TensorCat.code S).Obj) :
    (TensorCat.decode S).map ((TensorCat.decodeEncodeIso S).hom.app c) =
      (TensorCat.encodeDecodeIso S).hom.app ((TensorCat.decode S).obj c) :=
  ((TensorCat.codeEquivalence S).counit_app_functor c).symm

/-- A monoidal isomorphism of tensor categories on codes, as the comparison of decoding and
encoding of a central algebra. -/
abbrev algDecodeEncodeIso {A B : PrTensor.BrTensCat k} (C : PrTensor.CentralAlg A B) :
    algDecode C ⋙ algEncode C ≅ 𝟭 (AlgCode C) :=
  TensorCat.decodeEncodeIso (tens C.toTensCat)

variable {A B E : PrTensor.BrTensCat k} {C : PrTensor.CentralAlg A B}
  {D : PrTensor.CentralAlg B E} {T : PrTensor.CentralAlg A E}
  (c : PrTensor.CentralAlg.Composite C D T)

/-- The balanced functor of a composite of central algebras, balanced by the middle comparison. -/
abbrev compositeMiddleFunctor :
    letI := restrictRightAction (rightForget C) C.carrier
    letI := restrictLeftAction (leftForget D) D.carrier
    BalancedFunctor k B.carrier C.carrier D.carrier T.carrier :=
  middleBalancedFunctor (compositeMiddleForget c)
    (fun x ↦ ((compositeProj_bilinear c).cocontinuousLinear_left x).isRightExactLinear)
    (fun x ↦ ((compositeProj_bilinear c).cocontinuousLinear_right x).isRightExactLinear)

/-- The balanced functor of a composite of central algebras on codes. -/
def compositeCodedMiddle :
    letI := restrictRightAction (codedRight C) (AlgCode C)
    letI := restrictLeftAction (codedLeft D) (AlgCode D)
    BalancedFunctor k (BrCode B) (AlgCode C) (AlgCode D) (AlgCode T) :=
  codedMiddle (J := brDecode B) (compositeMiddleFunctor c) (decodedRight C) (decodedLeft D)
    (selfRightLinear (algDecode C)) (TensorCat.isCocontinuousLinear_decode (tens C.toTensCat))
    (selfLeftLinear (algDecode D)) (TensorCat.isCocontinuousLinear_decode (tens D.toTensCat))
    ⟨algEncode T, TensorCat.isCocontinuousLinear_encode (tens T.toTensCat)⟩

/-- It is a balanced Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct_compositeCodedMiddle :
    letI := restrictRightAction (codedRight C) (AlgCode C)
    letI := restrictLeftAction (codedLeft D) (AlgCode D)
    (compositeCodedMiddle c).IsBalancedDeligneKellyProduct := by
  have : (algEncode T).IsEquivalence :=
    (TensorCat.codeEquivalence (tens T.toTensCat)).isEquivalence_inverse
  exact isBalancedDeligneKellyProduct_codedMiddle (J := brDecode B) (compositeMiddleFunctor c)
    (decodedRight C) (decodedLeft D) _ _ _ _ _
    (selfRightLinearBack (algDecodeEncodeIso C))
    (TensorCat.isCocontinuousLinear_encode (tens C.toTensCat))
    (selfLeftLinearBack (algDecodeEncodeIso D))
    (TensorCat.isCocontinuousLinear_encode (tens D.toTensCat))
    (algDecodeEncodeIso C) (algEncodeDecodeIso C) (algDecodeEncodeIso D) (algEncodeDecodeIso D)
    (selfRight_unit _) (selfRight_counit _ _ (decode_decodeEncodeIso (tens C.toTensCat)))
    (selfLeft_unit _) (selfLeft_counit _ _ (decode_decodeEncodeIso (tens D.toTensCat)))
    (compositeMiddle_universal c)

/-- On the point, the balanced functor of the pairing of a composite of central algebras is a
balanced Deligne–Kelly product. -/
theorem isBalancedDeligneKellyProduct_compositePairing :
    ((compositePairing c).balancedFunctor 0 0
      le_rfl).toBalancedFunctor.IsBalancedDeligneKellyProduct := by
  refine isBalancedDeligneKellyProduct_congr (X := BrCode B) (M := AlgCode C) (N := AlgCode D)
    (P := AlgCode T) ?_ ?_ (compositeCodedMiddle c)
    ((compositePairing c).balancedFunctor 0 0 le_rfl).toBalancedFunctor ?_ ?_
    (isBalancedDeligneKellyProduct_compositeCodedMiddle c)
  · refine eq_of_heq (rightAction_ext_of_heq (C := BrCode B) (D := AlgCode C) rfl rfl
      HEq.rfl HEq.rfl
      (heq_of_eq (funext fun m ↦ funext fun a ↦ funext fun b ↦ Iso.ext ?_))
      (heq_of_eq (funext fun m ↦ Iso.ext ?_)))
    · change m ◁ δ (codedRightCenter C ⋙ Center.forget (AlgCode C)) a b ≫
          (α_ m _ _).inv = m ◁ (δ (codedRightCenter C) a b).f ≫ (α_ m _ _).inv
      rw [Functor.OplaxMonoidal.comp_δ]
      exact congrArg (fun t ↦ m ◁ t ≫ _) (Category.comp_id _)
    · change m ◁ η (codedRightCenter C ⋙ Center.forget (AlgCode C)) ≫ (ρ_ m).hom =
        m ◁ (η (codedRightCenter C)).f ≫ (ρ_ m).hom
      rw [Functor.OplaxMonoidal.comp_η]
      exact congrArg (fun t ↦ m ◁ t ≫ _) (Category.comp_id _)
  · refine eq_of_heq (leftAction_ext_of_heq (C := BrCode B) (D := AlgCode D) rfl rfl
      HEq.rfl HEq.rfl
      (heq_of_eq (funext fun a ↦ funext fun b ↦ funext fun n ↦ Iso.ext ?_))
      (heq_of_eq (funext fun n ↦ Iso.ext ?_)))
    · change δ (codedLeftCenter D ⋙ Center.forget (AlgCode D)) a b ▷ n ≫
          (α_ _ _ n).hom = (δ (codedLeftCenter D) a b).f ▷ n ≫ (α_ _ _ n).hom
      rw [Functor.OplaxMonoidal.comp_δ]
      exact congrArg (fun t ↦ t ▷ n ≫ _) (Category.comp_id _)
    · change η (codedLeftCenter D ⋙ Center.forget (AlgCode D)) ▷ n ≫ (λ_ n).hom =
        (η (codedLeftCenter D)).f ▷ n ≫ (λ_ n).hom
      rw [Functor.OplaxMonoidal.comp_η]
      exact congrArg (fun t ↦ t ▷ n ≫ _) (Category.comp_id _)
  · refine CategoryTheory.Functor.ext (fun m ↦ CategoryTheory.Functor.ext (fun n ↦ rfl) ?_) ?_
    · intro X Y f
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change (algEncode T).map ((compositeProj c).map
          (𝟙 ((algDecode C).obj m) ×ₘ (algDecode D).map f)) =
        (algEncode T).map ((compositeProj c).map ((algDecode C).map (𝟙 m) ×ₘ (algDecode D).map f))
      rw [CategoryTheory.Functor.map_id (algDecode C)]
    · intro X Y f
      refine NatTrans.ext (funext fun n ↦ ?_)
      rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      change (algEncode T).map ((compositeProj c).map
          ((algDecode C).map f ×ₘ 𝟙 ((algDecode D).obj n))) =
        (algEncode T).map ((compositeProj c).map ((algDecode C).map f ×ₘ (algDecode D).map (𝟙 n)))
      rw [CategoryTheory.Functor.map_id (algDecode D)]
  · refine heq_of_eq (funext fun m ↦ funext fun b ↦ funext fun n ↦ Iso.ext ?_)
    refine Eq.trans ?_ (compositePairing_balance c m b n).symm
    change (algEncode T).map ((compositeProj c).map
        ((δ (algDecode C) m ((codedRight C).obj b) ≫
          (algDecode C).obj m ◁ (decodedRight C).hom.app b) ×ₘ 𝟙 _) ≫
      (middleBalance (compositeMiddle c) ((algDecode C).obj m) ((brDecode B).obj b)
        ((algDecode D).obj n)).hom ≫
      (compositeProj c).map (𝟙 _ ×ₘ ((decodedLeft D).inv.app b ▷ (algDecode D).obj n ≫
        μ (algDecode D) ((codedLeft D).obj b) n))) = _
    rw [compositeMiddle_middleBalance]
    rfl

end BraidedDualizability.BrTensModel

end
