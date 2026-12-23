import Canon.TangleGeneral.Higher.Proofs.Meets.JetMark
import Canon.TangleGeneral.Higher.Proofs.Meets.ReadEquivalence

/-!
# The paths of frames of jets of a meet

Scaling paths of frames by weights is an action of the weights.  So a path of frames scaled back
by the weights of the factors of a jet starts at the frame with the factors undone, and scaled by
these weights again it is the path, also after taking planes.

## Main definitions

* `TangleGeneral.Higher.undoneFrames`: the paths with the factors undone.

## Main results

* `TangleGeneral.Higher.scaledFrames_scaledFrames`, `scaledFrames_zero_weights`: the action.
* `TangleGeneral.Higher.undoneFrames_zero`: they start at the tangent frame of the jet.
* `TangleGeneral.Higher.normalTurn_plane_undoneFrames`: **scaled turns put the factors back.**
-/

open Set
open scoped unitInterval

noncomputable section

-- The forms of jets are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The values of scaled frames. -/
theorem scaledFrames_apply (t : Fin (k + (n + 1)) → ℝ) (f : CapFrames k n) (u : I) :
    (scaledFrames (t, f)).1 u = (weightScale (1 - (u : ℝ)) t).comp (f.1 u) :=
  rfl

/-- **Scaling is additive in the weights.** -/
theorem scaledFrames_scaledFrames (t t' : Fin (k + (n + 1)) → ℝ) (f : CapFrames k n) :
    scaledFrames (t, scaledFrames (t', f)) = scaledFrames (t + t', f) := by
  refine Subtype.ext (ContinuousMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ funext fun b ↦ ?_)
  simp only [scaledFrames_apply, ContinuousLinearMap.comp_apply, weightScale_apply, Pi.add_apply]
  rw [← mul_assoc, ← Real.exp_add, ← mul_add, ← add_div]

/-- Without weights nothing moves. -/
theorem scaledFrames_zero_weights (f : CapFrames k n) : scaledFrames (0, f) = f := by
  refine Subtype.ext (ContinuousMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ funext fun b ↦ ?_)
  simp [scaledFrames_apply]

/-- **The path of frames with factors undone**: scaled back by their weights. -/
def undoneFrames (q : CapFrames k n × (Fin (k + n) → ℝ)) : CapFrames k n :=
  scaledFrames (-jetWeights q.2, q.1)

/-- It moves continuously with path and positive factors. -/
theorem continuous_undoneFrames {X : Type*} [TopologicalSpace X] {fx : X → CapFrames k n}
    {ax : X → Fin (k + n) → ℝ} (hf : Continuous fx) (ha : Continuous ax)
    (hpos : ∀ x r, 0 < ax x r) : Continuous fun x ↦ undoneFrames (fx x, ax x) :=
  scaledFrames.continuous.comp ((continuous_jetWeights ha hpos).neg.prodMk hf)

/-- **It starts at the frame of the jet with the factors undone.** -/
theorem undoneFrames_zero (f : CapFrames k n) {a : Fin (k + n) → ℝ} (ha : ∀ r, 0 < a r)
    (B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) →L[ℝ] ℝ) :
    (undoneFrames (f, a)).1 0 = jetTangent (startDir f, a, B) := by
  rw [undoneFrames, scaledFrames_zero]
  refine ContinuousLinearMap.ext fun v ↦ funext (Fin.lastCases ?_ fun r ↦ ?_)
  · show weightScale 1 (-jetWeights a) (f.1 0 v) (Fin.last (k + n)) = _
    rw [weightScale_apply, f.2.2.1, mul_zero]
    exact (jetTangent_last _ _).symm
  · show weightScale 1 (-jetWeights a) (f.1 0 v) r.castSucc = _
    rw [weightScale_apply, Pi.neg_apply, jetWeights_castSucc,
      show 1 * (-(-2 * Real.log (a r)) / 2) = Real.log (a r) by ring, Real.exp_log (ha r)]
    exact (jetTangent_castSucc (startDir f, a, B) v r).symm

/-- Scaled by the weights again it is the path. -/
theorem scaledFrames_jetWeights_undoneFrames (f : CapFrames k n) (a : Fin (k + n) → ℝ) :
    scaledFrames (jetWeights a, undoneFrames (f, a)) = f := by
  rw [undoneFrames, scaledFrames_scaledFrames, add_neg_cancel, scaledFrames_zero_weights]

/-- **Its turn scaled by the weights is the turn of the path.** -/
theorem normalTurn_plane_undoneFrames (f : CapFrames k n) (a : Fin (k + n) → ℝ) :
    normalTurn (jetWeights a, CapFrames.plane (undoneFrames (f, a))) = CapFrames.plane f := by
  rw [normalTurn_plane, scaledFrames_jetWeights_undoneFrames]

/-- The start of frames scaled by the weights of factors: the coordinates divided by these. -/
theorem startDir_scaledFrames_jetWeights (h : CapFrames k n) {a : Fin (k + n) → ℝ}
    (ha : ∀ r, 0 < a r) :
    startDir (scaledFrames (jetWeights a, h)) =
      (ContinuousLinearMap.mul ℝ (Fin (k + n) → ℝ) a⁻¹).comp (startDir h) := by
  refine ContinuousLinearMap.ext fun v ↦ funext fun r ↦ ?_
  show (scaledFrames (jetWeights a, h)).1 0 v r.castSucc = (a r)⁻¹ * h.1 0 v r.castSucc
  rw [scaledFrames_zero, ContinuousLinearMap.comp_apply, weightScale_apply, one_mul,
    exp_jetWeights (ha r)]

end TangleGeneral.Higher

end
