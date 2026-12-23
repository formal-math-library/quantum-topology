import Canon.PrTensor.Presentation.Proofs.Model4.Assembly.TopLabels
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.EdgeLabels
import Canon.PrTensor.Presentation.Proofs.Model4.CellOne.ObjectLabels
import Canon.PrTensor.Presentation.Proofs.Model4.CellTwo.TwoLabels

/-!
# The cells of all of `BrTens` reach all strings of Morita grids

Up to equivalence, braided tensor categories, central algebras, centered bimodule categories and
their functors are all the cells of the diagram of strings of Morita grids with degenerate sides,
and transformations are exactly the morphisms that fix the ends.

## Main results

* `BraidedDualizability.BrTensModel.isExhaustive_topLabels`: the labels of the top are exhaustive.
-/

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel GridDiagram GridCondition

universe u

variable (k : Type u) [Field k]

/-- The cells of the whole of `BrTens` reach all cells. -/
theorem isExhaustive_topLabels : (topLabels k).IsExhaustive where
  exists_obj x := by
    obtain ⟨X, f, hf⟩ := moritaGridCondition.exists_obj objCell (fun _ ↦ rfl) x
    exact ⟨⟨X, trivial⟩, f, hf⟩
  exists_one {X Y} x hl hr := by
    obtain ⟨C, f, hf⟩ := moritaGridCondition.exists_one (X := X.1) (Y := Y.1) x hl hr
    exact ⟨⟨C, trivial⟩, f, hf⟩
  exists_two {X Y C D} x hs ht hl hr := by
    obtain ⟨M, f, hf⟩ := exists_twoCell (C := C.1) (D := D.1) x hs ht hl hr
    exact ⟨⟨M, trivial⟩, f, hf⟩
  exists_three {X Y C D M N} x h₁ h₀ hs ht hl hr := by
    obtain ⟨F, e, he⟩ := exists_threeCell (M := M.1) (N := N.1) x h₁ h₀ hs ht hl hr
    exact ⟨⟨F, trivial⟩, e, he⟩
  four_bijective F F' := fourCell_bijective F.1 F'.1

end BraidedDualizability.BrTensModel

end
