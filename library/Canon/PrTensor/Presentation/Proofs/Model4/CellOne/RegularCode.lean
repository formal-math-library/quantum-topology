import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.CentralCode
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectPlane
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.CentralSystem

/-!
# Decoding and encoding on codes of braided tensor categories

Decoding and then encoding the code of a braided tensor category is monoidally isomorphic to the
identity.

## Main definitions

* `BraidedDualizability.BrTensModel.brDecodeEncodeIso`: the comparison.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open Canon Canon.Bridge.PrTensorCells

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {A : PrTensor.BrTensCat k}

/-- The monoidal comparison of decoding and then encoding with the identity, by name. -/
theorem decodeEncodeIso_isMonoidal (S : Canon.TensorCat.{u, u, u + 1} k) :
    NatTrans.IsMonoidal (TensorCat.decodeEncodeIso S).hom :=
  inferInstance

/-- The comparison of decoding and then encoding with the identity. -/
abbrev brDecodeEncodeIso : brDecode A ⋙ brEncode A ≅ 𝟭 (BrCode A) :=
  TensorCat.decodeEncodeIso (tens A.toTensCat)

instance : NatTrans.IsMonoidal (brDecodeEncodeIso (A := A)).hom := decodeEncodeIso_isMonoidal _

end BraidedDualizability.BrTensModel
