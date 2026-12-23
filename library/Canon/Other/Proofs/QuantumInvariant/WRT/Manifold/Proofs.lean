import Canon.Other.Proofs.Lemmas.QuantumInvariant.BandSlideInvariance
import Canon.Other.Proofs.Lemmas.QuantumInvariant.KirbySingleValued
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Canon.Other.Proofs.QuantumInvariant.WRT.Manifold

/-!
# Proof of the invariance of `τ_ζ` under Kirby moves
-/

noncomputable section

namespace Canon

/-- Framed links related by Kirby moves have one value `τ_ζ`, and a manifold has only the value of
its presentations.

Route: a diagram gives the value, which does not depend on the diagram; blow-ups keep it by the
division by the brackets of the curls, and band slides keep it
(`SpatialFramedLink.IsKirbyEquivalent.hasSameWRTValues`): a band slide is moved to a plumbing of
two annuli, in whose skein algebra of the punctured torus the Kirby colour absorbs the slide. By
Kirby's theorem (`ClosedOrientedManifold.IsWRTInvariant.unique`) presentations of
orientation-preservingly homeomorphic manifolds are Kirby equivalent. Departures: Lickorish's
handle-slide lemma for a circle with the Kirby colour in the solid torus is replaced by the
comparison in the punctured torus. -/
theorem wrt_kirby_invariance_proved (r : ℕ) (z : ℂˣ) (hr : 1 ≤ r)
    (hz : IsPrimitiveRoot (z : ℂ) (4 * r)) :
    (∀ L L' : SpatialFramedLink, L.IsKirbyEquivalent L' →
      ∃ x, ∀ y, ((if r = 1 then y = 1 else L.IsWRTValue r z y) ↔ y = x) ∧
        ((if r = 1 then y = 1 else L'.IsWRTValue r z y) ↔ y = x)) ∧
    ∀ (M : ClosedOrientedManifold 3) (L : SpatialFramedLink), M.IsPresentedBy L →
      ∃ x, (∀ L' : SpatialFramedLink, M.IsPresentedBy L' →
          ∀ y, (if r = 1 then y = 1 else L'.IsWRTValue r z y) ↔ y = x) ∧
        ∀ M' : ClosedOrientedManifold 3, AreOrientedHomeomorphic M.orientation M'.orientation →
          ∀ y, M'.IsWRTInvariant r z y ↔ y = x := by
  have hone : ∀ L : SpatialFramedLink,
      ∃ x, ∀ y, (if r = 1 then y = 1 else L.IsWRTValue r z y) ↔ y = x := fun L => by
    by_cases h1 : r = 1
    · exact ⟨1, fun y => by rw [if_pos h1]⟩
    obtain ⟨D, hD⟩ := L.exists_representsFramed
    exact ⟨D.wrtValue r z, fun y => by rw [if_neg h1, hD.isWRTValue_iff]⟩
  refine ⟨fun L L' h => ?_, fun M L hL => ?_⟩
  · obtain ⟨x, hx⟩ := hone L
    refine ⟨x, fun y => ⟨hx y, Iff.trans ?_ (hx y)⟩⟩
    by_cases h1 : r = 1
    · simp [h1]
    · simp only [if_neg h1]; exact (h.hasSameWRTValues r hr z hz y).symm
  obtain ⟨x, hx⟩ := hone L
  have key : ∀ y, M.IsWRTInvariant r z y ↔ y = x := fun y =>
    ⟨fun hy => ClosedOrientedManifold.IsWRTInvariant.unique hy
      ⟨⟨hr, hz⟩, L, hL, (hx x).2 rfl⟩,
      fun e => e.symm ▸ ⟨⟨hr, hz⟩, L, hL, (hx x).2 rfl⟩⟩
  refine ⟨x, fun L' hL' y => ?_, fun M' hMM' y => ?_⟩
  · obtain ⟨x', hx'⟩ := hone L'
    rw [hx' y, (key x').1 ⟨⟨hr, hz⟩, L', hL', (hx' x').2 rfl⟩]
  · refine Iff.trans ⟨?_, ?_⟩ (key y)
    · rintro ⟨h, L', ⟨N, hN, hNM⟩, hy⟩
      exact ⟨h, L', ⟨N, hN, hNM.trans hMM'.symm⟩, hy⟩
    · rintro ⟨h, L', ⟨N, hN, hNM⟩, hy⟩
      exact ⟨h, L', ⟨N, hN, hNM.trans hMM'⟩, hy⟩

end Canon
