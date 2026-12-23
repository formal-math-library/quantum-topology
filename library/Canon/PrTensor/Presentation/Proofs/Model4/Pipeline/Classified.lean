import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Segal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Spectator
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.SpectatorFibrant

/-!
# The classified strings of a Segal grid

The classified strings of a Segal diagram of grids have Kan values, are over one point Segal spaces
in all four directions and have weak equivalences as Segal maps. So their replacement is a functor
from Segal's category to 4-uple Segal spaces and has a symmetric monoidal complete completion.

## Main results

* `GridDiagram.IsSegalGrid.isSegalClassified`
* `GridDiagram.IsSegalGrid.exists_completion`
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.GridDiagram

open Canon Universe

variable {G : GridDiagram.{w}}

/-- The replaced strings of grids are injectively fibrant. -/
theorem isInjectivelyFibrant_replacedStrings (G : GridDiagram.{w}) :
    IsInjectivelyFibrant G.replacedStrings :=
  InjectiveReplacement.isInjectivelyFibrant G.kanComplex_stringSpace

/-- The classified strings of a Segal diagram of grids satisfy what their replacement needs. -/
theorem IsSegalGrid.isSegalClassified (h : G.IsSegalGrid) : G.IsSegalClassified := by
  have hX := isInjectivelyFibrant_replacedStrings G
  have hη := InjectiveReplacement.isLevelwiseWeakEquivalence_unit G.stringSpace
  have hf := fun a ↦ isInjectivelyFibrant_restrictIndices_insertFirst hX a
  have hs := fun q ↦ isInjectivelyFibrant_restrictIndices_insertSecond hX q
  have cf := fun a ↦ Nonempty.intro (classifyFirstIso a G.replacedStrings)
  have cs := fun q ↦ Nonempty.intro (classifySecondIso q G.replacedStrings)
  refine ⟨fun p ↦ kanComplex_classify h.isStringDiagram_atSecond hX hη p, fun i k ↦ ?_,
    fun m k ↦ isWeakEquivalence_segalMap_classify h hX hη hs cs m k.unop⟩
  fin_cases i
  · exact isSegalSpace_firstDirection_classify h hX hη hs cs k
  · exact isSegalSpace_secondDirection_classify h hX hη hf cf k
  · exact isSegalSpace_stringDirection_classify h.isStringDiagram_atSecond hX hη 1 k
  · exact isSegalSpace_chainDirection_classify h.isStringDiagram_atSecond hX hη 1 k

/-- Completions of the 4-fold Segal spaces underlying a Segal diagram of grids exist, naturally,
and form a symmetric monoidal complete 4-fold Segal space. -/
theorem IsSegalGrid.exists_completion (h : G.IsSegalGrid) :
    ∃ (B : HigherCat.SegalGamma ⥤ HigherCat.NUpleSimplicialSpace.{w} 4)
      (i : G.upleSpace ⋙ HigherCat.underlyingSegal 4 ⟶ B),
      (∀ j, HigherCat.IsCompletion (i.app j)) ∧ HigherCat.IsSymmetricMonoidalComplete B :=
  h.isSegalClassified.exists_completion

end BraidedDualizability.BrTensModel.GridDiagram
