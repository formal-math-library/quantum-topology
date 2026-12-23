import Canon.Other.Proofs.Lemmas.Manifold.Surgery.EvenPresentation.Manifold
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TauFour
import Canon.Other.Proofs.Manifold.CupCube
import Canon.Other.Proofs.Manifold.HomologySphere
import Canon.Other.Proofs.Manifold.LinkingForm
import Canon.Other.Proofs.Manifold.Rokhlin
import Canon.Other.Proofs.QuantumInvariant.KirbyMelvin
import Canon.Other.Proofs.QuantumInvariant.WRT.KirbyMelvinNormalisation
import Mathlib.Algebra.Module.ZMod

/-!
# The invariant at a fourth root of unity and the Rokhlin invariant: proof
-/

noncomputable section

namespace Canon

/-- An oriented integral homology sphere has a Rokhlin invariant, and at `ζ = √-1`, with any
quarter root, `τ_ζ` is `(-1)` to that power.

Route: the manifold is surgery on a framed link, and band slides with surgeries on unknots lead to
one with all framings even (`SpatialFramedLink.exists_related_even_framings`): slides leave at
most one characteristic knot, twists on three and on five of its strands unknot it, and it is
blown down. Homeomorphic manifolds are diffeomorphic (`exists_diffeomorph_of_homeomorph`), so this
is surgery in the sense of the Rokhlin invariant. For such a link the Kirby colour at a primitive
sixteenth root leaves the cable with two parallels of every component, whose bracket gives `(-1)`
to an eighth of the signature (`SpatialFramedLink.isWRTValue_four_iff_of_hasRokhlinValue`), and
Kirby's theorem (`SpatialFramedLink.IsSurgeryPresentation.isKirbyEquivalent`) makes this the only
value. Departures from Kirby and Melvin: no sum over spin structures and no Arf invariant of
sublinks is used. -/
theorem wrt_four_eq_neg_one_pow_rokhlin_proved (M : ClosedOrientedManifold 3)
    (hM : IsIntegralHomologySphere M.carrier) (z : ℂˣ) (hz : (z : ℂ) ^ 4 = Complex.I) :
    (∃ μ : ZMod 2, IsRokhlinInvariant M.orientation μ) ∧
      ∀ μ : ZMod 2, IsRokhlinInvariant M.orientation μ →
        ∀ x : ℂ, M.IsWRTInvariant 4 z x ↔ x = (-1) ^ μ.val :=
  ⟨ClosedOrientedManifold.exists_isRokhlinInvariant hM, fun _ hμ x =>
    ClosedOrientedManifold.isWRTInvariant_four_iff_of_singleValued hμ hz (fun _ _ ha hb =>
      ha.unique hb) x⟩

end Canon

end
