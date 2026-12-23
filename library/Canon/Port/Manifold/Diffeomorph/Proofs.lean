/-
Homeomorphic closed smooth 3-manifolds are diffeomorphic: proofs.
-/
import Canon.Lemmas.Manifold.SmallOrientedModel
import Canon.Lemmas.Port.Compare.OrientedHomeomorph
import Canon.Lemmas.Port.Manifold.Chartwise.Diffeomorph
import Canon.Port.Manifold.Diffeomorph.Statements

/-!
# Smoothing homeomorphisms of 3-manifolds: proof

The oriented version is in `Canon.Port.Manifold.Diffeomorph.Proofs.Oriented`, a module of its own,
so that each kernel check replays one closure.

## Main results

* `Canon.Port.nonempty_diffeomorph_of_homeomorph_proved`
-/

open scoped Manifold ContDiff

namespace Canon.Port

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {M' : Type*} [TopologicalSpace M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']

/-- Closed connected orientable smooth 3-manifolds that are homeomorphic are diffeomorphic.

Route: both manifolds have models in the lowest universe; for these the ported lemmas give the
diffeomorphism, by thickened dual skeleta of a triangulation and extension of a marked surface
diffeomorphism over the two sides. -/
theorem nonempty_diffeomorph_of_homeomorph_proved (hM : Manifold.IsOrientableB (𝓡 3) M)
    (hM' : Manifold.IsOrientableB (𝓡 3) M') (h : Nonempty (M ≃ₜ M')) :
    Nonempty (M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M') := by
  obtain ⟨o⟩ := hM
  obtain ⟨o'⟩ := hM'
  obtain ⟨f⟩ := h
  obtain ⟨N, _, _, _, oN, Φ, -⟩ := Manifold.exists_type_zero_diffeomorph o
  obtain ⟨N', _, _, _, oN', Φ', -⟩ := Manifold.exists_type_zero_diffeomorph o'
  have : T2Space N := Φ.toHomeomorph.symm.t2Space
  have : T2Space N' := Φ'.toHomeomorph.symm.t2Space
  have : CompactSpace N := Φ.toHomeomorph.symm.compactSpace
  have : CompactSpace N' := Φ'.toHomeomorph.symm.compactSpace
  have : ConnectedSpace N :=
    Φ.toHomeomorph.symm.surjective.connectedSpace Φ.toHomeomorph.symm.continuous
  have : ConnectedSpace N' :=
    Φ'.toHomeomorph.symm.surjective.connectedSpace Φ'.toHomeomorph.symm.continuous
  obtain ⟨Ψ⟩ := _root_.Port.nonempty_diffeomorph_of_homeomorph oN.toPort oN'.toPort
    ((Φ.toHomeomorph.trans f).trans Φ'.toHomeomorph.symm)
  exact ⟨(Φ.symm.trans Ψ).trans Φ'⟩

end Canon.Port
