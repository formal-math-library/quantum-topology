/-
The clause of the intertwiner invariant on homotopically aperiodic diffeomorphisms.
-/
import Canon.Bridge.Proofs.Surface.HomotopicallyAperiodic.PseudoAnosov

/-!
# Homotopically aperiodic diffeomorphisms are the pseudo-Anosov ones

## Main results

* `QuantumTeichmuller.punctured_isHomotopicallyAperiodic_iff_isPseudoAnosov`: the clause.
-/

open scoped Manifold ContDiff

namespace QuantumTeichmuller

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℝ, ℂ) ∞ S]

/-- An orientation-preserving diffeomorphism of a punctured surface is homotopically aperiodic
exactly when its mapping class is pseudo-Anosov. -/
theorem punctured_isHomotopicallyAperiodic_iff_isPseudoAnosov {ι₀ : S → Sbar} {g k : ℕ}
    (hS : Surface.IsPuncturedSurface ι₀ g k) (hk : 1 ≤ k) (hgk : 2 < 2 * g + k)
    (o : Manifold.Orientation 𝓘(ℝ, ℂ) S) (ψ : Surface.diffeoGroup o (∅ : Set S)) :
    (ψ : S ≃ₜ S).IsHomotopicallyAperiodic ↔
      Surface.Mod.IsPseudoAnosov (QuotientGroup.mk ψ : Surface.Mod o ∅) :=
  hS.isHomotopicallyAperiodic_iff_isPseudoAnosov hk hgk ψ

end QuantumTeichmuller
