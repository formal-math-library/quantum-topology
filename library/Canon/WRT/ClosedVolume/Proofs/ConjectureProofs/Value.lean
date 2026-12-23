/-
Existence and uniqueness of the SO(3) invariant of a closed connected oriented 3-manifold.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Bridge.Proofs.WRT.SO3Value
import Canon.Lemmas.Diagram.FramedOfPresents
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.WRT.FramedDiagramExists
import Canon.Lemmas.WRT.SurgeryTransport
import Canon.Other.Proofs.Manifold.Surgery.Presentation.Proofs.LickorishWallace
import Canon.WRT.SO3

/-!
# The SO(3) invariant of a closed connected oriented 3-manifold has one value

This is the first clause of the volume conjecture of Chen and Yang for the Reshetikhin–Turaev
invariants, for manifolds in every universe; it does not need hyperbolicity.

## Main results

* `ConjectureProofs.ChenYang.exists_isSurgery`: the theorem of Lickorish and Wallace over `ℝ³`.
* `ConjectureProofs.ChenYang.eq_of_isSO3Value`: two values are equal.
* `ConjectureProofs.ChenYang.existsUnique_isSO3Value`: there is exactly one value.
-/

noncomputable section

open scoped Manifold ContDiff
open Metric

namespace ConjectureProofs.ChenYang

/-- Two values of the SO(3) invariant of one oriented manifold are equal. -/
theorem eq_of_isSO3Value {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {oM : Manifold.Orientation (𝓡 3) M} {r : ℕ} {z z' : ℂ} (h : WRT.IsSO3Value r M oM z)
    (h' : WRT.IsSO3Value r M oM z') : z = z' := by
  obtain ⟨-, -, D, o, f, ⟨n, L, -, hL⟩, -⟩ := id h
  obtain ⟨-, T, -, hT⟩ := hL.exists_presented_areOrientedHomeomorphic
  exact (h.isSO3RTInvariant hT).eq (h'.isSO3RTInvariant hT)

/-- Every closed connected oriented manifold over `ℝ³` is the result of surgery on a framed link
of the sphere. -/
theorem exists_isSurgery {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) :
    ∃ (n : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n),
      Kirby.IsSurgery L M oM := by
  obtain ⟨F, N, ⟨F', -, hF'⟩, hMN⟩ := Canon.lickorish_wallace_proved ⟨M, oM.toOther⟩
  obtain ⟨g, hg⟩ := hMN.symm
  have : ConnectedSpace N.carrier := g.symm.surjective.connectedSpace g.symm.continuous
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_of_homeomorph _ _ g hg
  exact ⟨_, _, (Kirby.isSurgery_of_isIntegralSurgery hF' (Equiv.refl _)).of_diffeomorphic
    ⟨Φ, (Manifold.Orientation.preserves_toOther_iff _ _ Φ).1 hΦ⟩⟩

/-- **The first clause of the conjecture**: at every odd level from `3` on the SO(3) invariant of
a closed connected oriented 3-manifold exists and has one value. -/
theorem existsUnique_isSO3Value {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oM : Manifold.Orientation (𝓡 3) M) {r : ℕ} (hr : Odd r) (h3 : 3 ≤ r) :
    ∃! z : ℂ, WRT.IsSO3Value r M oM z := by
  obtain ⟨N, _, _, _, oN, Φ, hΦ⟩ := Manifold.exists_type_zero_diffeomorph oM
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  have : ConnectedSpace N :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  obtain ⟨n, L, hL⟩ := exists_isSurgery oN
  obtain ⟨P, o, f, hP⟩ := WRT.exists_isFramedDiagramOfSphere L
  have h : WRT.IsSO3Value r M oM (WRT.IsSO3Value.diagramValue r P o f) :=
    ⟨hr, h3, P, o, f, ⟨n, L, hP, hL.of_homeomorph Φ.toHomeomorph Φ.contMDiff hΦ⟩, rfl⟩
  exact ⟨_, h, fun z hz => eq_of_isSO3Value hz h⟩

end ConjectureProofs.ChenYang
