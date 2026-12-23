import Canon.PrTensor.Presentation.Proofs.Model4.SegalFields.StringDiagram

/-!
# The hypotheses of the pipeline for diagrams of strings of grids

For a condition kept by transposition, the hypotheses of the homotopical pipeline on its diagram of
strings reduce to gluing and lifting in one direction of the grids.

## Main results

* `BraidedDualizability.BrTensModel.GridCondition.isSegalGrid_stringDiagram`.
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

universe u

variable {k : Type u} [Field k]

/-- For a condition kept by transposition it is enough that, with the second index fixed, the
diagram of strings is a Segal diagram. -/
theorem GridCondition.isSegalGrid_stringDiagram (C : GridCondition k) (hC : C.transpose = C)
    (h : ∀ q, (C.stringDiagram.atSecond q).IsSegalDiagram) : C.stringDiagram.IsSegalGrid where
  isStringDiagram_atSecond := C.isStringDiagram_atSecond
  isSegalDiagram_atSecond := h
  isStringDiagram_atFirst := C.isStringDiagram_atFirst
  isSegalDiagram_atFirst a :=
    isSegalDiagram_of_iso (P := C.transpose.stringDiagram.atSecond a) (by rw [hC]; exact h a)
      (C.atFirstIso a)

end BraidedDualizability.BrTensModel

end
