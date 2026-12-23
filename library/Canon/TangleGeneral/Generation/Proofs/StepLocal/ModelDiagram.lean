import Canon.TangleGeneral.Generation.Proofs.StepLocal.Models
import Canon.TangleGeneral.Smoothing.Proofs.PointsModel

/-!
# Minima and extrema read on marked members

The curves whose horizontal points are minima, and those whose horizontal points are minima or
marked maxima, are read by the conditions of the minima and of the extrema on marked members.

## Main results

* `TangleGeneral.Generation.isReadBy_minimaCondition`, `isReadBy_extremaCondition`.
-/

open CategoryTheory HigherBord HigherTangle
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)

noncomputable section

namespace TangleGeneral.Generation

/-- The minima are read by their condition on marked members. -/
theorem isReadBy_minimaCondition (k : ℕ) :
    IsReadBy (minimumPoint (k := k)) (minimaCondition k) := fun σ ↦
  (isMarkedFamily_toLabelled_iff (fun A y _ ↦ IsFramedAt A y 0) (fun _ _ _ ↦ Iff.rfl) σ).trans
    (forall₂_congr fun _ hx ↦ isFramedAt_zero_iff σ.toPBordSimplex hx)

/-- The extrema are read by their condition on marked members. -/
theorem isReadBy_extremaCondition (k : ℕ) :
    IsReadBy (extremumPoint (k := k)) (extremaCondition k) := fun σ ↦
  (isMarkedFamily_toLabelled_iff (fun A y w ↦ IsFramedAt A y w ∧ IsFramedAt A y (-w))
    (fun _ _ _ ↦ Iff.rfl) σ).trans
      (forall₂_congr fun _ hx ↦ isFramedAt_and_neg_iff σ.toPBordSimplex hx)

end TangleGeneral.Generation
