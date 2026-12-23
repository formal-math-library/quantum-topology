import Canon.PrTensor.Presentation.Proofs.Model.ColourInduction
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridStrings

/-!
# Preimages along the projections of finite pointed sets

The projections of a finite pointed set to its points pull the only point of one back to the single
colours, so restriction along them is restriction to the single colours.

## Main results

* `BraidedDualizability.BrTensModel.isSingleColour_colourMap_proj`
-/

noncomputable section

open CategoryTheory

open Canon

namespace BraidedDualizability.BrTensModel

open TensModel

/-- The preimages of the point under the projections are the single colours. -/
theorem isSingleColour_colourMap_proj (m : ℕ) :
    IsSingleColour fun i : Fin m ↦ (colourMap (SegalGamma.proj m i)).toFun fun _ ↦ true :=
  fun a x ↦ by
    simp only [colourMap, SegalGamma.proj]
    split_ifs with h
    · simp [h]
    · simp [h]

end BraidedDualizability.BrTensModel

end
