import Canon.Other.Proofs.Lemmas.Manifold.Aspherical.Hierarchy
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Termination
import Canon.Other.Proofs.Manifold.Aspherical
import Canon.Other.Proofs.Knot.Sphere.Basic

/-!
# Asphericity of knot complements: the proof
-/

namespace Canon

/-- The complement of a smooth knot in the 3-sphere is of type `(G, 1)` and universally covered by
space.

Route: the passage rests on the sphere theorem and, for the universal cover, on Waldhausen's
hierarchies; here the cover is treated first and asphericity follows from it
(`IsUniversalCover.isEilenbergMacLaneSpaceOne`), so the sphere theorem is not used. Departures:
the covers of the exteriors are shown to be exhausted by balls along a hierarchy of compact sides
(`hasBallCovers_of_cut_of_chains`) cut by meridian discs (`IsCompactSide.induction_disc`) and by
surfaces of maps to the circle (`IsStage.hasSurfaceCut`), which is finite by counting parallel
pieces in a triangulation (`not_forall_isStageChain`); the union of balls is space by Brown's
monotone union theorem (`knot_complement_aspherical_of_isBallExhausted`). -/
theorem knot_complement_aspherical_proved (K : Set SphereThree) (hK : IsSmoothKnot K) :
    (∀ x : ↥Kᶜ, IsEilenbergMacLaneSpaceOne (FundamentalGroup ↥Kᶜ x) ↥Kᶜ) ∧
      ∃ p : EuclideanSpace ℝ (Fin 3) → ↥Kᶜ, IsUniversalCover p :=
  knot_complement_aspherical_of_finite_chains hK fun _ hO hB _ _ =>
    Chartwise.not_forall_isStageChain hO hB _ _

end Canon
