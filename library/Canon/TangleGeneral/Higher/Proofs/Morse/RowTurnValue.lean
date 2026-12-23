import Canon.TangleGeneral.Higher.Proofs.Birth.Param
import Canon.TangleGeneral.Higher.Proofs.Cap.TurnValue
import Canon.TangleGeneral.Higher.Proofs.Morse.ChartLemmas
import Canon.TangleGeneral.Higher.Proofs.Slots.ReadingIn

/-!
# The turns at the new points of marked tangles

Over the base plane the framing at a new point of a marked tangle is a turn of planes, whose
starting frame gives the tangent vectors there.

## Main definitions

* `TangleGeneral.Higher.newTurnValue G₀`: the turns at the new points.

## Main results

* `TangleGeneral.Higher.CapTurn.exists_startDir_eq`: the tangent vectors at the start.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle HigherCat
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap pathStart LabelledSimplex)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The tangent vectors at the start of a turn are given by its starting frame. -/
theorem CapTurn.exists_startDir_eq (γ : CapTurn k n)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))} (hv : v ∈ (γ.1 0).toSubmoduleᗮ) :
    ∃ τ, startDir (CapTurn.frames γ) τ = horizontal k n (boxCoords _ v) := by
  rw [γ.toSubmodule_eq 0, Submodule.orthogonal_orthogonal] at hv
  obtain ⟨w, rfl⟩ := hv
  refine ⟨EuclideanSpace.equiv (Fin (n + 1)) ℝ w, ?_⟩
  show horizontal k n (boxCoords _ (γ.frameAt 0
    ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm (EuclideanSpace.equiv (Fin (n + 1)) ℝ w)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

variable (G₀ : MarkCondition k (n + 1) (Mark k n))

/-- **The turns at the new points.** -/
def newTurnValue : (newMarking (baseMap 0 k (n + 1)) G₀).PointValue (CapTurn k n) :=
  (capTurnValue k n).restrict fun _ _ _ h ↦ h.1

end TangleGeneral.Higher

end
