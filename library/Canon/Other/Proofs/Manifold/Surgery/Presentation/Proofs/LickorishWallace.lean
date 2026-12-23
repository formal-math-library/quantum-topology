import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereSurgery
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.Surgery.FennRourkeMove
import Canon.Other.Proofs.Manifold.Surgery.Presentation

/-!
# The Lickorish–Wallace theorem: proof
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon

/-- Every closed connected oriented three-manifold is orientation-preservingly homeomorphic to the
result of surgery on some framed link in the sphere.

Route: Lickorish's proof, with flows in place of Heegaard splittings. A flow with one source and
one sink (`exists_heegaardFlow`) splits the manifold along a middle surface into the part below
and the part above (`HeegaardFlow.nonempty_middleSurface`); parts with equally many saddles are
alike (`HeegaardFlow.nonempty_lowEquiv_of_card_eq`). Cut systems of the surface differ by twists
(`exists_isTwistGenerated_image_eq`), regluing along a twist is surgery
(`IsGluedAlong.isSurgeryEquivalent_of_isTwistGenerated`), and a regluing that is linear near the
cut system extends over the lower part
(`HeegaardFlow.MiddleSurface.SaddleBands.exists_lowEquiv_collar`), so surgery on the manifold is
surgery on the double of its lower part (`HeegaardFlow.MiddleSurface.isSurgeryGood_double_iff`). The
sphere has a flow of every genus (`exists_heegaardFlow_sphere`), so every manifold is surgery on it
(`exists_isSurgeryEquivalent_orientedSphereThree`), which is surgery on a framed link
(`IsSurgeryEquivalent.exists_isSurgeryPresentation`). Departures: no triangulation is used, critical
values are not ordered, and comparisons are homeomorphisms smooth off finitely many points. -/
theorem lickorish_wallace_proved (M : ClosedOrientedManifold 3) [ConnectedSpace M.carrier] :
    ∃ (L : SpatialFramedLink) (N : ClosedOrientedManifold 3),
      L.IsSurgeryPresentation N.orientation ∧
        AreOrientedHomeomorphic M.orientation N.orientation := by
  obtain ⟨N, hN, f, _, _, hf, -⟩ := exists_isSurgeryEquivalent_orientedSphereThree M
  obtain ⟨L, hL⟩ := hN.exists_isSurgeryPresentation
  exact ⟨L, N, hL, f, hf⟩

end Canon
