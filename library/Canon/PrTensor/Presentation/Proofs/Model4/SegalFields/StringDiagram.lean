import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.DiagramIso
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.DiagramTranspose
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.GridPointAxioms
import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.StringColumn

/-!
# The diagram of strings of grids is a diagram of strings in either direction

For any condition on grids and with either index of the grids fixed, the columns of the diagram
are simplicial categories of strings, and over a point of the free index all edges and all
morphisms are invertible.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isStringDiagram_atSecond`,
  `GridCondition.isStringDiagram_atFirst`.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel Universe

universe u

variable {k : Type u} [Field k]

namespace GridCondition

variable (C : GridCondition k)

/-- With the second index fixed the diagram of strings of grids is a diagram of strings. -/
theorem isStringDiagram_atSecond (q : SimplexCategory) :
    (C.stringDiagram.atSecond q).IsStringDiagram where
  isStringColumn γ a := C.isStringColumn_atSecond q γ a
  isInvertibleString := C.isInvertibleString_point q
  isGroupoid := C.isGroupoid_point q

/-- With the first index fixed the diagram of strings of grids is a diagram of strings. -/
theorem isStringDiagram_atFirst (p : SimplexCategory) :
    (C.stringDiagram.atFirst p).IsStringDiagram :=
  isStringDiagram_of_iso (C.transpose.isStringDiagram_atSecond p) (C.atFirstIso p)

end GridCondition

end BraidedDualizability.BrTensModel

end
