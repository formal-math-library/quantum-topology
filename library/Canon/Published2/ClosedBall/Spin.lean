/-
The spin structure of the closed unit ball.
-/
import Canon.Lemmas.Links2.Manifold.ClosedBallCollar
import Canon.Published2.SpinStructure.Framing

/-!
# The spin structure of the closed unit ball

## Main definitions

* `Published2.ClosedBall.spinStructure n`: the spin structure of the closed unit ball of `ℝⁿ`.
-/

open scoped Manifold

noncomputable section

namespace Published2.ClosedBall

variable {n : ℕ} [NeZero n]

instance : ConnectedSpace (ClosedBall n) :=
  isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected ⟨0, by simp⟩)

/-- The **spin structure of the closed unit ball** of `ℝⁿ`, for `n ≥ 1`: the one that the ball, with
its standard orientation, inherits from `ℝⁿ`.

See more: standard textbooks -/
def spinStructure (p₀ : Manifold.OrientedFrameBundle (orientation n)) :
    Manifold.SpinStructureB (orientation n) p₀ :=
  SpinStructure.ofImmersion preserves_val (isSmoothDomain.contMDiff.of_le (by simp)) rfl p₀

end Published2.ClosedBall
