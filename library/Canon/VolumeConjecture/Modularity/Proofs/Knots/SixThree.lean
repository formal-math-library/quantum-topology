/-
The sum of the knot 6₃ at a cusp: splitting, saddle and the bound out of range.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Bounds
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeBounds
import Canon.VolumeConjecture.Modularity.Proofs.SixCrossingValues
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `6₃` at a cusp

The value at the rational number `x` is the sum at `exp (-2πix)` (`value_sixThree`).  The sum
splits at every cusp, and its real values out of range are below the level of the bounds at the
saddle of `Expansion.SixThree.saddleBounds`.

## Main results

* `VolumeConjecture.ModularityAux.SixThree.isSplittable`
* `VolumeConjecture.ModularityAux.SixThree.outOfRangeBelow`
-/

noncomputable section

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SixThree

open Expansion.SixThree (sumData)

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase := hasRootPhase_sixThree
  offset_eq j := by fin_cases j <;> rfl
  lin_eq i := by fin_cases i <;> norm_num [sumData]

/-- The signs of the symbols and the number of indices add up to three. -/
theorem signSum_add : sumData.signSum + 3 = 3 := by
  show ∑ j : Fin 6, _ + _ = _
  simp [sumData, Fin.sum_univ_six]

/-- The real values out of range are below the level `9 / 10` of the bounds at the saddle. -/
theorem outOfRangeBelow : OutOfRangeBelow sumData (9 / 10) :=
  outOfRangeBelow_sixThree (by norm_num)

end VolumeConjecture.ModularityAux.SixThree

end
