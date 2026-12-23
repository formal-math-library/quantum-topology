import Canon.TangleGeneral.Generation.Proofs.Arc.SlotReading
import Canon.TangleGeneral.Generation.Proofs.Arc.DownArcs
import Canon.TangleGeneral.Generation.Proofs.Members.ExtremumCells
import Canon.TangleGeneral.Generation.Proofs.StepLocal.OneExtremum
import Canon.TangleGeneral.Generation.Proofs.Steps.Maxima

/-!
# The cells of the minima and of the maxima are attached

The steps of one extremum in each member are those which the cells of extrema attach: the minima
of turns with smooth starting directions to the regular curves, and their maxima with signs to
the minima.

## Main results

* `TangleGeneral.Generation.isAttached_minimumFamily`: the minima are attached by their cell.
* `TangleGeneral.Generation.isAttached_maximumFamily`: the maxima are attached by their cell.
-/

open CategoryTheory Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable (k : ℕ)

/-- One minimum in each member allows only minima. -/
theorem oneMinimum_le_minimaCurves : oneMinimum k ≤ minimaCurves k :=
  onePointSub_le _ _ _

/-- One maximum in each member allows only minima and marked maxima. -/
theorem oneMaximum_le_maximaCurves : oneMaximum k ≤ maximaCurves k :=
  onePointSub_le _ _ _

/-- **The cell of the minima attaches them to the regular curves.** -/
theorem isAttached_minimumFamily :
    IsAttached (cellBoundaryWithι k (smoothTurnSet 0 k : SSet.{0}))
      (attachingMap (minimumFamily k).cellMap
        (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_noPoint)
          (minimumFamily k).cellMap (isCentred_minimumFamily k).not_mem_regularCurves_cellMap))
      (Sub.lift (minimumFamily k).cellMap (oneMinimum k)
          ((minimumFamily k).mem_cellMap _ mem_oneMinimum_minimumFamily) ≫
        Sub.homOfLE (oneMinimum_le_minimaCurves k))
      (Sub.homOfLE (regularCurves_le_minimaCurves k)) :=
  (isCentred_minimumFamily k).isAttached_minimaCurves (isCentredStep_oneMinimum k)
    (oneMinimum_le_minimaCurves k) mem_oneMinimum_minimumFamily (isLocal_oneMinimum_le _)
    (isWeakEquivalence_originTurn_minimumFamily k)
    fun _ t ↦ isWeakEquivalence_slotReading t

/-- **The cell of the marked maxima attaches them to the minima.** -/
theorem isAttached_maximumFamily :
    IsAttached (cellBoundaryWithι k (smoothSignedTurnSet 0 k : SSet.{0}))
      (attachingMap (maximumFamily k).cellMap
        (IsCentredStep.mem_pointsSub_app_iff (hP₀ := isExactCondition_minimumPoint)
          (maximumFamily k).cellMap not_mem_minimaCurves_maximumFamily))
      (Sub.lift (maximumFamily k).cellMap (oneMaximum k)
          ((maximumFamily k).mem_cellMap _ mem_oneMaximum_maximumFamily) ≫
        Sub.homOfLE (oneMaximum_le_maximaCurves k))
      (Sub.homOfLE (minimaCurves_le_maximaCurves k)) :=
  (isCentred_maximumFamily k).isAttached_maxima markPairing_maximumFamily_ne_zero
    mem_oneMaximum_maximumFamily not_mem_minimaCurves_maximumFamily (isCentredStep_oneMaximum k)
    (oneMaximum_le_maximaCurves k) (isLocal_oneMaximum_le _)
    (isWeakEquivalence_originSignedTurn_maximumFamily k)
    fun K t ↦ isWeakEquivalence_slotSignedReading (hasDownArcs K) (oneMaximum_le_maximaCurves k) t

end TangleGeneral.Generation
