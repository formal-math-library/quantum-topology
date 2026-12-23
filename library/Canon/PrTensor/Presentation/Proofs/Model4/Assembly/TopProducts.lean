import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectLabels
import Canon.PrTensor.Presentation.Proofs.Model4.Product.FourProductCell

/-!
# Products and unit of the cells of all of `BrTens`

In the diagram of strings of Morita grids the cells of all of `BrTens` have products with exact
faces, and the unit is the category of vector spaces.

## Main definitions

* `BraidedDualizability.BrTensModel.topProducts`: the products.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

universe u

variable (k : Type u) [Field k]

/-- The products of the cells of the whole of `BrTens`, and the unit. -/
def topProducts : (topLabels k).Products where
  exists_unit x := moritaGridCondition.exists_unit (objCell (PrTensor.BrTensCat.vect k)) rfl x
  objProd T := objProdCell T
  objProd_faces T := objProdCell_faces T
  oneProd PC := oneProdCell PC
  oneProd_faces PC := oneProdCell_faces PC
  exists_flip h := exists_flipCell h
  twoProd E := twoProdCell E
  twoProd_faces E := twoProdCell_faces E
  threeProd _ he := threeProdCell he
  threeProd_faces _ he := threeProdCell_faces he
  exists_fourProd _ _ _ _ _ hζ := exists_fourProdCell hζ

end BraidedDualizability.BrTensModel

end
