/-
Any two full chains are carried onto one another by an orientation-preserving homeomorphism.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsExtension
import Canon.Surface.Wajnryb.Proofs.ChainsSmoothing
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Surface.Homeotopy

/-!
# Transitivity on full chains

On a closed oriented surface of genus `g ≥ 1` the orientation-preserving homeomorphisms act
transitively on chains of `2 g` curves.

## Main results

* `Surface.ClosedOriented.exists_homeomorph_chain`: the homeomorphism between two surfaces.
-/

open Set
open scoped Manifold ContDiff

namespace Surface

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [TopologicalSpace S']
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] [T2Space S'] {g : ℕ}

/-- Chains of `2 g` curves on closed oriented surfaces of genus `g` are carried onto one another,
curve by curve, by an orientation-preserving homeomorphism of the surfaces. -/
theorem ClosedOriented.exists_homeomorph_chain (Sg : ClosedOriented S g)
    (Sg' : ClosedOriented S' g) (hg : 1 ≤ g) {c : ℕ → Set S} {c' : ℕ → Set S'}
    (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1))
    (hc' : IsCurveChain fun i : Fin (2 * g) => c' (i + 1)) :
    ∃ h : S ≃ₜ S', Sg.orientation.HomeomorphPreserves Sg'.orientation h ∧
      ∀ i, 1 ≤ i → i ≤ 2 * g → h '' c i = c' i := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  have := Sg'.isOfType.compactSpace
  have hX : Canon.HasPlaneCharts S := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  obtain ⟨P⟩ := hc.exists_chainPlumbing Sg.orientation (by omega)
  obtain ⟨P'⟩ := hc'.exists_chainPlumbing Sg'.orientation (by omega)
  obtain ⟨h, hh, hcore⟩ := P.exists_homeomorph P' (by omega) hX
    (hc.nonempty_homeomorph_compl Sg hg) (hc'.nonempty_homeomorph_compl Sg' hg)
  refine ⟨h, hh, fun i h1 hin => ?_⟩
  rw [← P.range_core i h1 hin, ← P'.range_core i h1 hin, ← range_comp]
  exact congrArg range (funext fun x => hcore i h1 hin x)

end Surface
