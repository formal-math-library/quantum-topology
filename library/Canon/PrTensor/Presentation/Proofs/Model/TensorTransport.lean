import Canon.Other.Proofs.HigherCategory.BraidedMorita.TensorCategory
import Canon.PrTensor.Presentation.Proofs.Model.Code
import Mathlib.CategoryTheory.Monoidal.Transport

/-!
# Coded presentable tensor categories

Every tensor category has a code, and its tensor structure moves to the category of the code,
where it stays linear and cocontinuous in each variable.

## Main definitions

* `BraidedDualizability.TensModel.TensorCat.code`: a code of a tensor category;
* `BraidedDualizability.TensModel.TensorCat.decode`: the monoidal equivalence of the code with the
  category;
* `BraidedDualizability.TensModel.TensorCat.encode`: a monoidal quasi-inverse to it.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel.TensorCat

open Canon

universe u

variable {k : Type u} [Field k] (S : Canon.TensorCat.{u, u, u + 1} k)

/-- A code of a tensor category. -/
def code : PrCode k :=
  haveI := S.isLocallyPresentable
  (PrCode.exists_equivalence k S.carrier).choose

/-- The category of the code of a tensor category is equivalent to it. -/
def codeEquivalence : (code S).Obj ≌ S.carrier :=
  haveI := S.isLocallyPresentable
  (PrCode.exists_equivalence k S.carrier).choose_spec.choose

/-- The equivalence with a code is linear and cocontinuous. -/
theorem isCocontinuousLinear_codeEquivalence :
    IsCocontinuousLinear k (codeEquivalence S).functor :=
  haveI := S.isLocallyPresentable
  (PrCode.exists_equivalence k S.carrier).choose_spec.choose_spec

/-- The equivalence with a code is additive. -/
instance : (codeEquivalence S).functor.Additive :=
  (isCocontinuousLinear_codeEquivalence S).additive

/-- The equivalence with a code is linear. -/
instance : (codeEquivalence S).functor.Linear k :=
  (isCocontinuousLinear_codeEquivalence S).linear

/-- The tensor structure of a tensor category on the category of its code. -/
instance codeMonoidal : MonoidalCategory (code S).Obj :=
  Monoidal.transport (codeEquivalence S).symm

/-- The functor from the category of the code, as a monoidal functor. -/
def decode : (code S).Obj ⥤ S.carrier :=
  (codeEquivalence S).functor

/-- Decoding is an equivalence. -/
instance : (decode S).IsEquivalence :=
  inferInstanceAs (codeEquivalence S).functor.IsEquivalence

/-- Decoding is monoidal. -/
instance : (decode S).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (codeEquivalence S).symm).inverse.Monoidal

/-- Decoding is additive. -/
instance : (decode S).Additive :=
  inferInstanceAs (codeEquivalence S).functor.Additive

/-- Decoding is linear. -/
instance : (decode S).Linear k :=
  inferInstanceAs ((codeEquivalence S).functor.Linear k)

/-- Decoding is linear and cocontinuous. -/
theorem isCocontinuousLinear_decode : IsCocontinuousLinear k (decode S) :=
  isCocontinuousLinear_codeEquivalence S

/-- The code is preadditive monoidal. -/
instance : MonoidalPreadditive (code S).Obj :=
  monoidalPreadditive_of_faithful (decode S)

/-- The code is linear monoidal. -/
instance : MonoidalLinear k (code S).Obj :=
  MonoidalLinear.ofFaithful k (decode S)

/-- The tensor product with a fixed left factor preserves small colimits. -/
instance (X : (code S).Obj) : PreservesColimitsOfSize.{u, u} (tensorLeft X) := by
  have := S.preservesColimits_tensorLeft ((decode S).obj X)
  have : PreservesColimitsOfSize.{u, u} (tensorLeft X ⋙ decode S) :=
    preservesColimits_of_natIso (F := decode S ⋙ tensorLeft ((decode S).obj X))
      (Functor.Monoidal.commTensorLeft (decode S) X)
  exact preservesColimits_of_reflects_of_preserves (tensorLeft X) (decode S)

/-- The tensor product with a fixed right factor preserves small colimits. -/
instance (X : (code S).Obj) : PreservesColimitsOfSize.{u, u} (tensorRight X) := by
  have := S.preservesColimits_tensorRight ((decode S).obj X)
  have : PreservesColimitsOfSize.{u, u} (tensorRight X ⋙ decode S) :=
    preservesColimits_of_natIso (F := decode S ⋙ tensorRight ((decode S).obj X))
      (Functor.Monoidal.commTensorRight (decode S) X)
  exact preservesColimits_of_reflects_of_preserves (tensorRight X) (decode S)

/-- The functor to the category of the code, quasi-inverse to decoding, as a monoidal functor. -/
def encode : S.carrier ⥤ (code S).Obj :=
  (codeEquivalence S).inverse

/-- Encoding is monoidal. -/
instance : (encode S).Monoidal :=
  inferInstanceAs (Monoidal.equivalenceTransported (codeEquivalence S).symm).functor.Monoidal

/-- Encoding is linear and cocontinuous. -/
theorem isCocontinuousLinear_encode : IsCocontinuousLinear k (encode S) :=
  ⟨inferInstanceAs (codeEquivalence S).inverse.Additive,
    inferInstanceAs ((codeEquivalence S).inverse.Linear k),
    (codeEquivalence S).symm.toAdjunction.leftAdjoint_preservesColimits⟩

/-- Decoding and then encoding is isomorphic to the identity. -/
def decodeEncodeIso : decode S ⋙ encode S ≅ 𝟭 (code S).Obj :=
  (Monoidal.equivalenceTransported (codeEquivalence S).symm).counitIso

/-- The comparison of decoding and encoding with the identity is monoidal. -/
instance : NatTrans.IsMonoidal (decodeEncodeIso S).hom :=
  inferInstanceAs
    (NatTrans.IsMonoidal (Monoidal.equivalenceTransported (codeEquivalence S).symm).counit)

/-- Encoding followed by decoding is the identity. -/
def encodeDecodeIso : encode S ⋙ decode S ≅ 𝟭 S.carrier :=
  (codeEquivalence S).counitIso

/-- The comparison of encoding and decoding with the identity is monoidal. -/
instance : NatTrans.IsMonoidal (encodeDecodeIso S).hom :=
  inferInstanceAs
    (NatTrans.IsMonoidal (Monoidal.equivalenceTransported (codeEquivalence S).symm).unitIso.inv)

end BraidedDualizability.TensModel.TensorCat

end
