import Canon.TangleGeneral.Generation.Proofs.StepLocal.ArcExtremum
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Clopen
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Excision
import Canon.TangleGeneral.Generation.Proofs.StepLocal.ModelDiagram
import Canon.TangleGeneral.Generation.Proofs.StepLocal.ModelExtrema
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Transfer

/-!
# One extremum in each member is local

In continuous families of marked members whose horizontal points are minima, or extrema, extrema
are stable, so the families of members with one extremum of a sign include locally in all, and
having one is open and closed along families.  Hence the marked curves which are regular or one
minimum with its arc in each member include locally in the curves with only minima, and those with
one marked maximum in the curves with only minima and marked maxima.

## Main results

* `TangleGeneral.Generation.isLocal_oneMinimum_le`, `isLocal_oneMaximum_le`: the locality.
-/

open HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Excision.CutModel (HasStableExtrema)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- **One minimum in each member is local among the curves with only minima.** -/
theorem isLocal_oneMinimum_le (h : oneMinimum k ≤ minimaCurves k) :
    IsLocal (Sub.homOfLE h) :=
  isLocal_homOfLE_of_oneExtremum _ (isOpenCondition_minimaCondition k)
    (isReadBy_minimaCondition k) 1 h
    (fun hv ↦ HasStableExtrema.isClopen_hasOneExtremum
      (hasStableExtrema_minimaCondition (baseMap 0 k 1)) hv
      (Or.inl rfl))
    (fun σ hσ ↦ (mem_oneMinimum_iff σ).trans (and_iff_right hσ))
    (HasStableExtrema.isLocal_oneExtremumSub_ι (hasStableExtrema_minimaCondition (baseMap 0 k 1))
      (fun hv s ↦ injOn_snd_markedCutModel hv s 0) (Or.inl rfl))

/-- **One marked maximum in each member is local among the curves with only minima and marked
maxima.** -/
theorem isLocal_oneMaximum_le (h : oneMaximum k ≤ maximaCurves k) :
    IsLocal (Sub.homOfLE h) :=
  isLocal_homOfLE_of_oneExtremum _ (isOpenCondition_extremaCondition k)
    (isReadBy_extremaCondition k) (-1) h
    (fun hv ↦ HasStableExtrema.isClopen_hasOneExtremum
      (hasStableExtrema_extremaCondition (baseMap 0 k 1)) hv
      (Or.inr rfl))
    (fun σ hσ ↦ (mem_oneMaximum_iff σ).trans (and_iff_right hσ))
    (HasStableExtrema.isLocal_oneExtremumSub_ι (hasStableExtrema_extremaCondition (baseMap 0 k 1))
      (fun hv s ↦ injOn_snd_markedCutModel hv s 0) (Or.inr rfl))

end TangleGeneral.Generation
