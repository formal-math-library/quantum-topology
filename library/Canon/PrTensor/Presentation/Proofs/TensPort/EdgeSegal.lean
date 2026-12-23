import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.LevelOneComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Segal
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.ColumnSegal
import Canon.PrTensor.Presentation.Proofs.TensPort.PipelineComplete

/-!
# The replaced columns

The replaced columns of a Segal diagram of strings are Segal spaces in all three directions at
every level, their last direction is essentially constant where the second index vanishes and their
Segal maps are weak equivalences.
-/

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram

open Canon

open MultiSimplicialSpace

variable {P : TensorMoritaDiagram}

/-- The Segal maps of the replaced columns are weak equivalences. -/
theorem IsSegalDiagram.isWeakEquivalence_segalMap_replacedColumns (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (m : ℕ) (k : (MultiSimplex 3)ᵒᵖ) :
    IsWeakEquivalence (P.replacedColumns.segalMap m k) :=
  GammaSpace.isWeakEquivalence_segalMap_of_levelwise
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.columnStage)
    (GammaSpace.kanComplex_classify_obj 1 h.isSegalAlong_replacedStrings)
    h.isInjectivelyFibrant_replacedColumns.kanComplex_obj m k
    (isWeakEquivalence_segalMap_classify hs h P.isInjectivelyFibrant_replacedStrings
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace) m k)

/-- The replaced columns are Segal spaces in every direction at every level. -/
theorem IsSegalDiagram.isSegalSpace_direction_replacedColumns (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (m : ℕ) (j : Fin 3) (k : MultiSimplex 3) :
    ((P.replacedColumns.level m).direction j k).IsSegalSpace := by
  have hB := h.isInjectivelyFibrant_replacedColumns
  have hA := P.isInjectivelyFibrant_replacedStrings
  refine GammaSpace.isSegalSpace_direction_of_one hB
    (hs.isWeakEquivalence_segalMap_replacedColumns h) ?_ m
  refine SimplicialSpace.IsSegalSpace.of_levelwise ?_
    (isLevelwiseWeakEquivalence_direction P.isLevelwiseWeakEquivalence_toReplacedColumns j k)
    fun _ ↦ (hB.gammaLevel (SegalGamma.mk 1)).kanComplex_obj _
  fin_cases j
  · exact isSegalSpace_classify_first hs h hA
      (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.stringSpace) k
  · exact isSegalSpace_direction_classify_self (h.isSegalAlong_replacedStrings 1) k
  · exact GammaSpace.isSegalSpace_classify_of_gt hA (h.isSegalAlong_replacedStrings 1) k (by decide)
      fun k' ↦ (P.isCompleteSegalSpace_direction_replacedStrings 1 k').toIsSegalSpace

/-- The replaced columns are spaces of Segal lines along every direction. -/
theorem IsSegalDiagram.isSegalAlong_replacedColumns (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (m : ℕ) (j : Fin 3) : IsSegalAlong j (P.replacedColumns.level m) where
  isDiscretelyFibrant k :=
    isDiscretelyFibrant_direction (h.isInjectivelyFibrant_replacedColumns.gammaLevel _) j k
  isSegalSpace := hs.isSegalSpace_direction_replacedColumns h m j

variable (P) in
/-- Where the second index vanishes the replaced columns are essentially constant in the last. -/
theorem isWeakEquivalence_map_replacedColumns_toZeroAbove (m : ℕ) (k : MultiSimplex 3)
    (hk : k 1 = ⦋0⦌) :
    IsWeakEquivalence ((P.replacedColumns.level m).map (toZeroAbove 1 k).op) := by
  have hη := GammaSpace.isLevelwiseWeakEquivalence_levelComparison 1 (replacedStrings P) m
    (InjectiveReplacement.isLevelwiseWeakEquivalence_unit P.columnStage)
  refine (IsWeakEquivalence.comp_iff_right (hη (op (zeroAbove 1 k)))).1 ?_
  exact (congrArg IsWeakEquivalence (NatTrans.naturality _ _)).mp
    ((isWeakEquivalence_classify_toZeroAbove hk).comp (hη _))

end BraidedDualizability.BrTensModel.Universe.TensorMoritaDiagram
