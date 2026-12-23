import Canon.PrTensor.Presentation.Proofs.Model.CellData
import Canon.PrTensor.Presentation.Proofs.Model.StringDiagram
import Canon.PrTensor.Presentation.Proofs.Model.TwoExchange

/-!
# The exchange of two points and products of collages

Restricted along the exchange of the two points, the level diagram of a product of collages is
that of the product with the two factors exchanged, on the nose.

## Main results

* `BraidedDualizability.TensModel.LevelData.pullback_exchange_ofProduct`
-/

universe u

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.TensModel

open BrTensModel.Universe

namespace LevelData

open UnitVect

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

/-- The colour of the preimage of a subset under the exchange of the points. -/
theorem twoColour_swapPoints (S : Fin 2 → Bool) :
    twoColour ((SegalGamma.colour swapPoints).toFun S) = TwoPart.exchange (twoColour S) := by
  change twoValue (S 1) (S 0) = TwoPart.exchange (twoValue (S 0) (S 1))
  cases S 0 <;> cases S 1 <;> rfl

/-- Restricted along the exchange of the points, the diagram of a product is that of the
exchanged product. -/
theorem pullback_exchange_ofProduct (Φ : CollageProduct A B C) :
    (ofProduct Φ).pullback (SegalGamma.colour swapPoints) OrderHom.id = ofProduct Φ.flip :=
  pullback_ofProduct_of_exchange Φ twoColour_swapPoints

end LevelData

end BraidedDualizability.TensModel

end
