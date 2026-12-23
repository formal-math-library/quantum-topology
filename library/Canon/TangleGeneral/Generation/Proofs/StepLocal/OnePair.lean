import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairCurvesUpTo
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairLocal
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairOpen
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairSmoothing
import Canon.TangleGeneral.Generation.Proofs.StepLocal.PairUpToCurves
import Canon.TangleGeneral.Generation.Proofs.StepLocal.UnionTransfer

/-!
# One pair is local among the curves with framed heights

The continuous families whose members all have only extrema, or are all pair members up to
trimming, include locally in all families of marked members with framed height.  Smooth families
model these continuous ones, so the marked curves of this kind include locally in those with
framed heights, and halving carries them into the curves with only extrema or the form of a pair.

## Main results

* `TangleGeneral.Generation.isLocal_pairUpToCurves_le`: pairs up to trimming are local.
* `TangleGeneral.Generation.isLocal_pairCurves_le_framedCurves`: **one pair is local.**
-/

open CategoryTheory HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- **Pairs up to trimming are local among the curves with framed heights.** -/
theorem isLocal_pairUpToCurves_le :
    IsLocal (Sub.homOfLE (pairUpToCurves_le_framedCurves k)) := by
  refine isLocal_homOfLE_of_two (hP := isLocalCondition_framedPoint) isOpen_setOf_framedCondition
    (isReadBy_framedCondition k) (pairUpToCurves_le_framedCurves k)
    (Y := pairOrExtremaSub (baseMap 0 k 1))
    (fun a ↦ IsMarkedAt (extremaCondition k) a) (fun a ↦ IsPairUpTo a.base (markValue a))
    (fun K ↦ isWeakEquivalence_restrictPointwise_extrema _ K)
    (fun K ↦ isWeakEquivalence_restrictPointwise_pairUpTo _ K)
    (fun K ↦ isWeakEquivalence_restrictPointwise_extrema_pairUpTo _ K)
    (fun σ hσ ↦ ?_) (fun v ↦ ?_)
    (isLocal_pairOrExtremaSub_ι _)
  · exact (mem_pairUpToCurves_iff σ).trans (and_iff_right hσ)
  · exact mem_pairOrExtremaSub_iff

/-- **One pair is local among the curves with framed heights:** the curves with only extrema or
the form of a pair include locally in those with framed heights. -/
theorem isLocal_pairCurves_le_framedCurves :
    IsLocal (Sub.homOfLE (pairCurves_le_framedCurves k)) := by
  rw [← Sub.homOfLE_comp (pairCurves_le_upTo (A := pairUpToCurves k) mem_pairUpToCurves_iff)
    (pairUpToCurves_le_framedCurves k)]
  exact (isLocal_pairCurves_le_upTo mem_pairUpToCurves_iff).comp isLocal_pairUpToCurves_le

end TangleGeneral.Generation
