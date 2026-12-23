/-
Tests for the ball with two balls removed as a bordism.
-/
import Canon.Bordism.BallsRemoved.Sanity
import Canon.Published2.Bordism.BallMinusTwoBalls

/-!
# Tests for the ball with two balls removed

It is identified with the domain of Euclidean space and with its three parametrised spheres; this
determines its class in the bordism category; it is an elementary cobordism; it is connected and
homeomorphic to the domain; in dimension two it is the round pair of pants, and it is commutative
and has the disc as a unit.
-/

namespace Published2.Bordism.BallMinusTwoBallsSanity

open BordismB BallsRemovedSanity CategoryTheory MonoidalCategory

variable {m : ℕ} [NeZero m]

/-- Property. The bordism is the closed unit ball without two open balls of radius `1 / 4`, with
the parametrisations of its three boundary spheres by translation and scaling. -/
theorem exists_isStandardBallMinusTwoBalls :
    ∃ ι, IsStandardBallMinusTwoBalls (ballMinusTwoBalls m) ι :=
  Classical.choose_spec (HandleCalculus.exists_standardBallMinusTwoBalls (m := m) NeZero.one_le)

/-- Property. Every bordism with these properties is isomorphic to it, by an orientation-preserving
diffeomorphism that respects the ends. -/
theorem equiv_of_isStandardBallMinusTwoBalls
    {W : BordismB ((ClosedOrientedManifold.sphere m).sum (ClosedOrientedManifold.sphere m))
      (ClosedOrientedManifold.sphere m)} {ι : W.carrier → EuclideanSpace ℝ (Fin (m + 1))}
    (h : IsStandardBallMinusTwoBalls W ι) : (ballMinusTwoBalls m).Equiv W :=
  BallsRemovedSanity.equiv_of_isStandardBallMinusTwoBalls
    exists_isStandardBallMinusTwoBalls.choose_spec h

/-- Link. Its class is one of the elementary cobordisms that are cut out of balls and cylinders. -/
theorem isPuncturedElementary_mk :
    Hom.IsPuncturedElementary (Hom.mk (ballMinusTwoBalls m)) :=
  .ballMinusTwoBalls _ _ exists_isStandardBallMinusTwoBalls.choose_spec

/-- Property. It is connected. -/
theorem connectedSpace : ConnectedSpace (ballMinusTwoBalls m).carrier :=
  connectedSpace_of_isStandardBallMinusTwoBalls exists_isStandardBallMinusTwoBalls.choose_spec

/-- Value. As a space it is the closed unit ball without the two open balls. -/
theorem nonempty_homeomorph :
    Nonempty ((ballMinusTwoBalls m).carrier ≃ₜ
      (Metric.closedBall 0 1 \ (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) :
          Set (EuclideanSpace ℝ (Fin (m + 1))))) := by
  obtain ⟨ι, h⟩ := exists_isStandardBallMinusTwoBalls (m := m)
  exact ⟨(isEmbedding_of_isSmoothDomain (isSmoothDomain_of_isEuclideanDomain h.1)).toHomeomorph.trans
    (Homeomorph.setCongr h.2.1)⟩

/-- Link. In dimension two it is the pair of pants, with its boundary circles read as the unit
circle of the Euclidean plane. -/
theorem mk_eq_mk_roundPants :
    Hom.mk (ballMinusTwoBalls 1) = Hom.mk roundPantsBordism :=
  Hom.mk_eq_mk (equiv_of_isStandardBallMinusTwoBalls isStandardBallMinusTwoBalls_roundPantsBordism)

/-- Property. In dimension two the disc, glued into the first hole, leaves a cylinder. -/
theorem mk_whiskerRight_comp_mk_one
    {B : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.sphere 1)}
    {β : B.carrier → EuclideanSpace ℝ (Fin (1 + 1))} (hB : IsStandardBall B β) :
    ((Hom.mk B : 𝟙_ (ClosedOrientedManifold 1) ⟶ ClosedOrientedManifold.sphere 1) ▷
        ClosedOrientedManifold.sphere 1) ≫
      (Hom.mk (ballMinusTwoBalls 1) : ClosedOrientedManifold.sphere 1 ⊗
        ClosedOrientedManifold.sphere 1 ⟶ ClosedOrientedManifold.sphere 1) =
      (λ_ (ClosedOrientedManifold.sphere 1)).hom :=
  mk_whiskerRight_comp_mk hB exists_isStandardBallMinusTwoBalls.choose_spec

end Published2.Bordism.BallMinusTwoBallsSanity
