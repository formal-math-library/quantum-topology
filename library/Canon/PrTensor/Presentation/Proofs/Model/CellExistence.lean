import Canon.PrTensor.Presentation.Proofs.Model.CellCollage
import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model.CollagePointHom

/-!
# Every collage on a point is that of a presentable tensor category

The category of a code with a cocontinuous tensor structure is itself a presentable tensor
category, and its code decodes to it monoidally. So every collage on `[0]` is the target of an
equivalence from that of a tensor category.

## Main definitions

* `BraidedDualizability.TensModel.TensorCat.ofCode`: the tensor category of a coded one.

## Main results

* `BraidedDualizability.TensModel.exists_collageHom_point`: every collage on a point maps to that
  of a tensor category.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory Simplicial

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] (A : PrCode k)
  [MonoidalCategory A.Obj] [MonoidalPreadditive A.Obj] [MonoidalLinear k A.Obj]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorLeft X)]
  [∀ X : A.Obj, PreservesColimitsOfSize.{u, u} (tensorRight X)]

/-- The tensor category of a coded tensor category. -/
def TensorCat.ofCode : Canon.TensorCat.{u, u, u + 1} k where
  carrier := A.Obj
  preservesColimits_tensorLeft X := inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorLeft X))
  preservesColimits_tensorRight X :=
    inferInstanceAs (PreservesColimitsOfSize.{u, u} (tensorRight X))

/-- The code of the tensor category of a code decodes to that code. -/
def TensorCat.decodeOfCode : (TensorCat.code (ofCode A)).Obj ⥤ A.Obj :=
  TensorCat.decode (ofCode A)

instance : (TensorCat.decodeOfCode A).Monoidal :=
  inferInstanceAs (TensorCat.decode (TensorCat.ofCode A)).Monoidal

instance : (TensorCat.decodeOfCode A).IsEquivalence :=
  inferInstanceAs (TensorCat.decode (TensorCat.ofCode A)).IsEquivalence

/-- Decoding to a code is linear and cocontinuous. -/
theorem TensorCat.isCocontinuousLinear_decodeOfCode :
    IsCocontinuousLinear k (decodeOfCode A) :=
  TensorCat.isCocontinuousLinear_decode (ofCode A)

/-- Every collage on a point maps to that of a presentable tensor category. -/
theorem exists_collageHom_point (B : CollageData k ⦋0⦌) :
    ∃ S : Canon.TensorCat.{u, u, u + 1} k, Nonempty (CollageHom B (TensorCat.collage S)) := by
  let := B.monoidal 0
  let := B.monoidalPreadditive 0
  have := B.monoidalLinear 0
  have : ∀ X : B.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorLeft X) :=
    fun X ↦ (B.cocontinuous_left le_rfl le_rfl X).preservesColimits
  have : ∀ X : B.Cell 0 0 le_rfl, PreservesColimitsOfSize.{u, u} (tensorRight X) :=
    fun X ↦ (B.cocontinuous_right le_rfl le_rfl X).preservesColimits
  let S := TensorCat.ofCode (B.hom 0 0 le_rfl)
  let G := TensorCat.decodeOfCode (B.hom 0 0 le_rfl)
  let H : CollageHom (TensorCat.collage S) (Collage.point (B.hom 0 0 le_rfl)) :=
    Collage.pointMap G (TensorCat.isCocontinuousLinear_decodeOfCode _)
  have : ∀ i j h, (H.app i j h).IsEquivalence := fun _ _ _ ↦ inferInstanceAs G.IsEquivalence
  refine ⟨S, ?_⟩
  rw [Collage.eq_point B]
  exact ⟨H.inverse⟩

end BraidedDualizability.TensModel

end
