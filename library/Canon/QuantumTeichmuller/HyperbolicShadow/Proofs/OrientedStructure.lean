/-
The oriented hyperbolic structure of a mapping torus and the holonomy of the fibre, given a
complete structure of finite volume.
-/
import Canon.Lemmas.Hyperbolic.OrientedStructure
import Canon.Lemmas.Surface.PuncturedType
import Canon.Lemmas.Surface.TypeCompact

/-!
# Existence of the fibre holonomy from a structure of finite volume

For a punctured surface a complete structure of finite volume of the mapping torus, with
orientation preserving group, or its mirror image, induces the given orientation, and it gives a
holonomy of the fibre on the deck group.

## Main results

* `QuantumTeichmuller.exists_orientedStructure_and_deckHolonomy`.
-/

open scoped Manifold
open scoped ENNReal

noncomputable section

namespace QuantumTeichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) 1 S] {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  {G : Type*} [Group G] [MulAction G E] {π : E → S} {ι₀ : S → Sbar} {g k : ℕ}

/-- A complete structure of finite volume of the mapping torus of a homeomorphism of a punctured
surface gives one that induces the orientation and a holonomy of the fibre on the deck group. -/
theorem exists_orientedStructure_and_deckHolonomy (hS : Surface.IsPuncturedSurface ι₀ g k)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (φ : S ≃ₜ S) (hπ : IsQuotientCoveringMap π G)
    (K₀ : Hyperbolic.CompleteStructure (MappingTorusB φ))
    (hΓ : K₀.Γ ≤ Hyperbolic.orientationPreserving) (hvol : K₀.volume < ∞) :
    (∃ K : Hyperbolic.CompleteStructure (MappingTorusB φ),
      Hyperbolic.IsOrientedFor o φ K ∧ K.volume < ∞) ∧
      ∃ r, Hyperbolic.IsDeckHolonomy o φ hπ r := by
  have : ConnectedSpace S := hS.isOfType.connectedSpace
  obtain ⟨K, hK, hKvol⟩ := K₀.exists_isOrientedFor o hΓ
  exact ⟨⟨K, hK, hKvol ▸ hvol⟩, K₀.exists_isDeckHolonomy o hπ hΓ⟩

end QuantumTeichmuller

end
