/-
Tests for the closed unit ball as an oriented bordism.
-/
import Canon.Bordism.BallsRemoved
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Published2.ClosedBall.Bordism

/-!
# Tests for the closed unit ball as a bordism

The ball is a standard ball in the sense of the library: it fills the unit sphere, which it has as
its boundary with the outward normal first.  It is connected, and read backwards it has the opposite
orientation.
-/

namespace Published2.ClosedBall.BordismSanity

open scoped Manifold ContDiff
open BordismB

variable {m : ℕ}

/-- Link. The ball is a standard ball, by its inclusion into `ℝᵐ⁺¹`: the inclusion is a smooth
embedding onto the closed unit ball, preserves orientation, and carries the outgoing boundary to the
unit sphere by the identity. -/
theorem isStandardBall_fromEmpty : IsStandardBall (fromEmpty m) val :=
  ⟨⟨isSmoothDomain.injective, isSmoothDomain.contMDiff, isSmoothDomain.lift, preserves_val⟩,
    Subtype.range_coe, fun z => by
      refine (val_collar _).trans ?_
      simp [Manifold.halfLineMk]⟩

/-- Property. The ball is an elementary cobordism, and so is the ball read backwards: they are the
unit and the trace of a field theory. -/
theorem isPuncturedElementary :
    Hom.IsPuncturedElementary (Hom.mk (fromEmpty m)) ∧
      Hom.IsPuncturedElementary (Hom.mk (toEmpty m)) :=
  ⟨.ball _ _ isStandardBall_fromEmpty, .sphereMinusBall _ _ isStandardBall_fromEmpty⟩

/-- Property. The ball is connected. -/
theorem connectedSpace_fromEmpty (m : ℕ) : ConnectedSpace (fromEmpty m).carrier :=
  isConnected_iff_connectedSpace.1 ⟨⟨0, by simp⟩, (convex_closedBall _ _).isPreconnected⟩

/-- Property. The ball read backwards is connected. -/
theorem connectedSpace_toEmpty (m : ℕ) : ConnectedSpace (toEmpty m).carrier :=
  connectedSpace_fromEmpty m

/-- Property. The ball read backwards has the same points and the opposite orientation. -/
theorem reverses_toEmpty :
    (toEmpty m).orientation.Reverses (Manifold.Orientation.euclidean (m + 1))
      (val : ClosedBall (m + 1) → _) :=
  Manifold.Orientation.neg_reverses_iff.2 preserves_val

end Published2.ClosedBall.BordismSanity
