import Canon.PrTensor.Presentation.Proofs.Model.BalancedCode
import Canon.PrTensor.Presentation.Proofs.Model.BalancedTransport
import Canon.PrTensor.Presentation.Proofs.Model.CodeMapEquivalence

/-!
# Balanced Deligne–Kelly products on codes

The codes of the categories in a balanced Deligne–Kelly product of presentable bimodule categories
form one again: restricting along decoding in the middle, pulling back along decoding of the two
factors and encoding the product are all equivalences.

## Main results

* `BraidedDualizability.TensModel.BimoduleBalancedFunctor.isBalancedDeligneKellyProduct_coded`:
  the coded balanced functor is universal if the original one is.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {C D E : Canon.TensorCat.{u, u, u + 1} k}
  {M : Canon.TensorCatBimodule C D} {N : Canon.TensorCatBimodule D E}
  {R : Canon.TensorCatBimodule C E}

/-- A balanced Deligne–Kelly product of bimodule categories is one of their codes. -/
theorem BimoduleBalancedFunctor.isBalancedDeligneKellyProduct_coded
    (B : Canon.BimoduleBalancedFunctor k C.carrier D.carrier E.carrier M.carrier N.carrier
      R.carrier)
    (hB : B.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    (coded B).toBalancedFunctor.IsBalancedDeligneKellyProduct := by
  have h₁ : (decoded B).toBalancedFunctor.IsBalancedDeligneKellyProduct :=
    isBalancedDeligneKellyProduct_restrict (TensorCat.decode D) hB
  let a := TensorCatBimodule.decodeEncodeIso (M := M)
  let a' := TensorCatBimodule.encodeDecodeIso M
  let b := TensorCatBimodule.decodeEncodeIso (M := N)
  let b' := TensorCatBimodule.encodeDecodeIso N
  have : (TensorCatBimodule.decode M).toFunctor.IsEquivalence :=
    inferInstanceAs (TensorCatBimodule.codeEquivalence M).functor.IsEquivalence
  have : (TensorCatBimodule.decode N).toFunctor.IsEquivalence :=
    inferInstanceAs (TensorCatBimodule.codeEquivalence N).functor.IsEquivalence
  have h₂ := isBalancedDeligneKellyProduct_pullback (TensorCatBimodule.decode M).toFunctor
    (TensorCatBimodule.encode M).toFunctor (TensorCatBimodule.decode N).toFunctor
    (TensorCatBimodule.encode N).toFunctor
    (TensorCatBimodule.isCocontinuousLinear_decode M)
    (TensorCatBimodule.isCocontinuousLinear_encode M)
    (TensorCatBimodule.isCocontinuousLinear_decode N)
    (TensorCatBimodule.isCocontinuousLinear_encode N)
    { hom := a.hom.toNatTrans
      inv := a.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans a.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans a.inv_hom_id }
    { hom := a'.hom.toNatTrans
      inv := a'.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans a'.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans a'.inv_hom_id }
    { hom := b.hom.toNatTrans
      inv := b.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans b.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans b.inv_hom_id }
    { hom := b'.hom.toNatTrans
      inv := b'.inv.toNatTrans
      hom_inv_id := congrArg BimoduleTransformation.toNatTrans b'.hom_inv_id
      inv_hom_id := congrArg BimoduleTransformation.toNatTrans b'.inv_hom_id }
    (fun m d ↦ (Category.assoc _ _ _).symm.trans
      ((a.hom.right_comm m d).trans (Category.comp_id _)))
    (fun m d ↦ (Category.assoc _ _ _).symm.trans
      ((a'.hom.right_comm m d).trans (Category.comp_id _)))
    (fun d n ↦ (Category.assoc _ _ _).symm.trans
      ((b.hom.left_comm d n).trans (Category.comp_id _)))
    (fun d n ↦ (Category.assoc _ _ _).symm.trans
      ((b'.hom.left_comm d n).trans (Category.comp_id _)))
    h₁
  let G : CocontinuousLinearFunctor k R.carrier (TensorCatBimodule.code R).Obj :=
    ⟨(TensorCatBimodule.encode R).toFunctor, TensorCatBimodule.isCocontinuousLinear_encode R⟩
  have : G.obj.IsEquivalence :=
    inferInstanceAs (TensorCatBimodule.codeEquivalence R).inverse.IsEquivalence
  exact h₂.postcompObj G

end BraidedDualizability.TensModel

end
