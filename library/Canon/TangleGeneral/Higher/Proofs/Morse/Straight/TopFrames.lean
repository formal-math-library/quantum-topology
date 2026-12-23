import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotFrames

/-!
# The saddles of a slot at the top index are over the tangent planes

Above the inner index no coordinate is a row, so the companion of a plane through the axes of the
rows is the plane itself.  So the frames chosen for the saddle graphs over a slot of the top index
frame the tangent planes at the centres, and the graphs do not tilt there.

## Main results

* `TangleGeneral.Higher.rowPlaneProj_of_lt`: the companion is the plane.
* `TangleGeneral.Higher.restSlope_zero_slotSaddles`: **no tilt at the centres.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Continuous

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- **Above the inner index the companion of a plane is the plane.** -/
theorem rowPlaneProj_of_lt (hj : n < j)
    (P : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) : rowPlaneProj j P = P := by
  have h : rowProj k n j = 0 := ContinuousLinearMap.ext fun w ↦ funext fun i ↦ by
    rw [rowProj_apply, if_neg fun hi ↦ hj.not_ge hi.1]
    rfl
  simp [rowPlaneProj, zeroRowProj, h]

variable {G G₀ : MarkCondition k (n + 1) (Mark k n)}
  (h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (hjn : j ≤ n + 1)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- **At the top index the saddle graphs of a slot do not tilt at their centres.** -/
theorem restSlope_zero_slotSaddles (hj : n < j) {L : SimplexCategoryᵒᵖ}
    (y : (SaddleSource.graphs (hasPatches_morseSlotSource h₀ hle hjn t)).obj L)
    (s : ExtSimplex L.unop.len) : ((slotSaddles h₀ hle hjn t).graph y).restSlope 0 s = 0 := by
  let D := morseSlotSource h₀ hle hjn t
  let Γ := (slotSaddles h₀ hle hjn t).graph y
  refine ContinuousLinearMap.ext fun z ↦ ?_
  have hu : ((0 : Fin 0 → ℝ), Γ.frame s z) ∈
      verticalSpace (D.family y.1.1.1.1.1.1).M
        ((0 : Fin 0 → ℝ), D.centre y.1.1.1.1.1.1 s, s) := by
    show ((0 : Fin 0 → ℝ), D.rowFrame s y.1.1.1.1 z) ∈ _
    rw [SaddleSource.rowFrame, rowPlaneProj_of_lt hj]
    exact centreProj_mem (d := k + n) s _
  have e := ((slotSaddles h₀ hle hjn t).isLift y).centreTilt_eq (s := s) hu
  rw [leftInverse_apply (Γ.injective_frame s), sub_self] at e
  simp only [SaddleGraph.centreTilt, ContinuousLinearMap.comp_apply] at e
  rw [show leftInverse (Γ.frame s) (Γ.frame s z) = z from leftInverse_apply (Γ.injective_frame s) z]
    at e
  exact e

end TangleGeneral.Higher

end
