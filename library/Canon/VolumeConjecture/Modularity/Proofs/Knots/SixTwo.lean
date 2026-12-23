/-
The sum of the knot 6₂ at a cusp: splitting, saddle and the bound out of range.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Expansion
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeBounds
import Canon.VolumeConjecture.Modularity.Proofs.SixCrossingValues
import Canon.VolumeConjecture.Modularity.Proofs.Splitting.Phase

/-!
# The sum of `6₂` at a cusp

The value at the rational number `x` is `exp (-2πix)` times the sum at `exp (2πix)`
(`value_sixTwo`).  The sum splits at every cusp, and the level of the box certificate of its
expansion is above the real values out of range.

## Main results

* `VolumeConjecture.ModularityAux.SixTwo.isSplittable`
* `VolumeConjecture.ModularityAux.SixTwo.saddleBounds`
* `VolumeConjecture.ModularityAux.SixTwo.outOfRangeBelow`
-/

noncomputable section

open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux.SixTwo

open Expansion.SixTwo (sumData saddleRoot saddleData saddleData_check certificate certificate_check)

/-- The data of the sum split at every cusp. -/
theorem isSplittable : IsSplittable sumData where
  rootPhase := hasRootPhase_sixTwo
  offset_eq j := by fin_cases j <;> rfl
  lin_eq i := by fin_cases i <;> norm_num [sumData]

/-- The boxes hold the saddle. -/
theorem certificate_holdsSaddle : certificate.holdsSaddle saddleData = true := by decide +kernel

/-- The bounds at the saddle. -/
theorem saddleBounds {u : ℂ} (hu : saddleRoot.IsRoot u) :
    sumData.SaddleBounds (fun k => (saddleData.point u k).re)
      (fun k => (saddleData.point u k).im) (certificate.regionSet sumData)
      (certificate.coreSet sumData) ((certificate.height : ℝ) / 2 ^ 20)
      ((certificate.formLower : ℝ) / (GridTable.unit : ℕ))
      ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  BoxCertificate.saddleBounds certificate_check
    (BoxCertificate.re_mem_of_holdsSaddle saddleData_check certificate_holdsSaddle hu)
    (BoxCertificate.im_mem_of_holdsSaddle certificate_holdsSaddle hu)
    (SaddleData.gradient_eq_zero hu saddleData_check)

/-- The signs of the symbols and the number of indices add up to three. -/
theorem signSum_add : sumData.signSum + 3 = 3 := by
  show ∑ j : Fin 5, _ + _ = _
  simp [sumData, Fin.sum_univ_five]

/-- The real values out of range are below the level of the certificate. -/
theorem outOfRangeBelow :
    OutOfRangeBelow sumData ((certificate.level : ℝ) / (GridTable.unit : ℕ)) :=
  outOfRangeBelow_sixTwo (by norm_num [certificate, GridTable.unit])

end VolumeConjecture.ModularityAux.SixTwo

end
