import Canon.PrTensor.Presentation.Proofs.Model4.Product.BraidedPlanes
import Canon.PrTensor.Presentation.Proofs.Model4.Product.PlaneFlip

/-!
# Exchanged products of constant planes

The product of constant planes of an exchanged product of braided tensor categories is the
exchanged product of constant planes, so that exchanging the two colours of the grid of a product
gives the grid of the exchanged product.

## Main results

* `BraidedDualizability.BrTensModel.brPlaneProduct_flip`
-/

noncomputable section

namespace BraidedDualizability.BrTensModel

universe u

variable {k : Type u} [Field k] {X Y Z : PrTensor.BrTensCat k}

/-- The plane product of an exchanged product is the exchanged plane product. -/
theorem brPlaneProduct_flip (T : PrTensor.BrTensCat.Product X Y Z) (Q : Type) [Preorder Q] :
    brPlaneProduct (brProductFlip T) Q = (brPlaneProduct T Q).flip :=
  rfl

end BraidedDualizability.BrTensModel

end
