import Canon.TangleGeneral.Higher.Proofs.Meets.MeetEnd
import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.SlotFrames

/-!
# The tilts of the saddle graphs over a slot read the rows alone

The plane of a saddle graph over a slot is the companion of the tangent plane through the axes of
the rows.  So its vectors with vanishing rows are tangent, and the tilt at the centre vanishes on
them, as straightening in a meet asks.

## Main results

* `TangleGeneral.Higher.SaddleSource.exists_tangent_rowFrame`: such vectors are tangent.
* `TangleGeneral.Higher.restSlope_slotSaddles_eq_zero`: **the tilts vanish on them.**
-/

open CategoryTheory Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Generation (OffBoundary)
open TangleGeneral.Continuous

noncomputable section

-- The second derivative is valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n j : ℕ}

/-- The values of a chosen frame with vanishing rows are tangent at the centre. -/
theorem SaddleSource.exists_tangent_rowFrame {X : SSet.{0}} {K : Fin (k + (n + 1)) → ℕ}
    (D : SaddleSource X k n j K) {L : SimplexCategoryᵒᵖ} (w : D.frameMargins.marked.obj L)
    (s : ExtSimplex L.unop.len) {z : Fin (n + 1) → ℝ} (hz : rowProj k n j (D.rowFrame s w z) = 0) :
    ((0 : Fin 0 → ℝ), D.rowFrame s w z) ∈
      verticalSpace (D.family w.1.1).M ((0 : Fin 0 → ℝ), D.centre w.1.1 s, s) := by
  have h := D.isRowPlane w.1.1 s
  have hrow : rowProj k n j (w.1.2 s z) = 0 := by
    rw [← h.rowProj_rowPlaneProj]
    exact hz
  have he : D.tangentProj w.1.1 s (D.rowFrame s w z) = D.rowFrame s w z := by
    show D.tangentProj w.1.1 s (rowPlaneProj j _ (w.1.2 s z)) = rowPlaneProj j _ (w.1.2 s z)
    simp [rowPlaneProj, hrow, h.apply_zeroRowProj]
  rw [← he]
  exact centreProj_mem (d := k + n) s _

variable {G G₀ : MarkCondition k (n + 1) (Mark k n)}
  (h₀ : IsGoodOffHorizontal (baseMap 0 k (n + 1)) G₀)
  (hle : ∀ {U e v}, G₀.Good U e v → G.Good U e v) (hj : j ≤ n)
  {J : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (HigherCat.cellIndex (k + (n + 1)) (k + (n + 1))) J)

/-- **The tilt at the centre of a saddle graph over a slot vanishes where the rows do.** -/
theorem restSlope_slotSaddles_eq_zero {L : SimplexCategoryᵒᵖ}
    (y : (SaddleSource.graphs
      (hasPatches_morseSlotSource h₀ hle (hj.trans n.le_succ) t)).obj L)
    (s : ExtSimplex L.unop.len) {z : Fin (n + 1) → ℝ}
    (hz : z ∈ ((slotSaddles h₀ hle (hj.trans n.le_succ) t).graph y).others s) :
    ((slotSaddles h₀ hle (hj.trans n.le_succ) t).graph y).restSlope 0 s z = 0 := by
  set Γ := (slotSaddles h₀ hle (hj.trans n.le_succ) t).graph y
  have hrow : rowProj k n j (Γ.frame s z) = 0 := by
    rw [← Γ.frame_rowCoords, (Γ.rowCoords_eq_zero_iff hj s z).2 hz, map_zero]
  have h := ((slotSaddles h₀ hle (hj.trans n.le_succ) t).isLift y).centreTilt_eq (s := s)
    (u := Γ.frame s z) ((morseSlotSource h₀ hle (hj.trans n.le_succ) t).exists_tangent_rowFrame
      y.1.1.1.1 s hrow)
  rwa [SaddleGraph.centreTilt, ContinuousLinearMap.comp_apply,
    leftInverse_apply (Γ.injective_frame s), sub_self] at h

end TangleGeneral.Higher

end
