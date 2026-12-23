import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopHComp
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopThreeCompose
import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopTwoComp
import Canon.PrTensor.Presentation.Proofs.Model4.CompA.CompositeCells

/-!
# Composites of the cells of all of `BrTens`

Composites of central algebras and of centered bimodule categories, along an object and along a
1-morphism, and composites and whiskerings of centered functors are triangles and prisms in the
diagram of strings of Morita grids, with the cells of their parts as faces.

## Main definitions

* `BraidedDualizability.BrTensModel.topComposites`: the composites of the labels of the top.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe u

variable (k : Type u) [Field k]

/-- The composites of the cells of the whole of `BrTens`. -/
def topComposites : (topLabels k).Composites where
  oneComp c := oneCompCell c
  oneComp_faces c := oneCompCell_faces c
  twoHComp c := twoHCompCell c
  twoHComp_faces c := twoHCompCell_faces c
  exists_threeHComp _ _ _ h := exists_threeHCompCell h
  twoComp c := twoCompCell c
  twoComp_faces c := twoCompCell_faces c
  exists_threeComp _ _ _ h := exists_threeCompCell h
  threeCompose F F' := threeCompCell F.1 F'.1
  threeCompose_faces F F' := threeCompCell_faces F.1 F'.1
  exists_whisker η θ := exists_fourWhiskerCell η θ

end BraidedDualizability.BrTensModel

end
