import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopComposites
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopExhaustive
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopProducts

/-!
# The cell data of all of `BrTens`

The cells of the whole of `BrTens` in strings of Morita grids reach all cells and have composites,
products and a unit: they are cell data, the input of labels of a presentation.

## Main definitions

* `BraidedDualizability.BrTensModel.topCellData`: the cell data.
-/

noncomputable section

namespace BraidedDualizability.BrTensModel

universe u

variable (k : Type u) [Field k]

/-- The cell data of the whole of `BrTens` in strings of Morita grids. -/
def topCellData : CellData4 (⊤ : PrTensor.SubBrTens k) (moritaGrids k) where
  labels := topLabels k
  exhaustive := isExhaustive_topLabels k
  composites := topComposites k
  products := topProducts k

end BraidedDualizability.BrTensModel

end
