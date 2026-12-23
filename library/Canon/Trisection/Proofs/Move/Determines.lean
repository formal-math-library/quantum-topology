/-
A diagram determines its manifold, from the rigidity of handle decompositions.
-/
import Canon.Lemmas.HandleCalculus.Trisection.Connected
import Canon.Trisection.Proofs.Move.DiagramLevels
import Canon.Trisection.Proofs.Move.DiagramTrisection

/-!
# A diagram determines its manifold

The nodes of two manifolds of one diagram have corresponding levels, so rigidity makes the
manifolds diffeomorphic.

## Main results

* `HandleCalculus.diffeomorphic_of_isDiagramOf`: the diffeomorphism, given rigidity.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- **A diagram determines its manifold**, given the rigidity of decompositions with levels
related by slides. -/
theorem diffeomorphic_of_isDiagramOf
    (hrig : ∀ (M M' : Type) [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M] [TopologicalSpace M'] [ChartedSpace E4 M']
      [IsManifold (𝓡 4) ∞ M'] [T2Space M'] [CompactSpace M'] [ConnectedSpace M'] {f : M → ℝ}
      {f' : M' → ℝ} {N : Cerf.Node M} {N' : Cerf.Node M'} {o : Manifold.Orientation (𝓡 4) M}
      {o' : Manifold.Orientation (𝓡 4) M'}, Canon.IsMorseFunction (𝓡 4) f → Cerf.IsNodeOf f N →
        Canon.IsMorseFunction (𝓡 4) f' → Cerf.IsNodeOf f' N' → AreSlideRelated N o N' o' →
          o.Diffeomorphic o')
    {T : Trisection.Diagram} {X X' : Manifold.OrientedManifold.{0} (𝓡 4)}
    (hX : Trisection.IsDiagramOf T X) (hX' : Trisection.IsDiagramOf T X') :
    ∃ ψ : X.carrier ≃ₘ⟮𝓡 4, 𝓡 4⟯ X'.carrier, X.orientation.Preserves X'.orientation ψ := by
  obtain ⟨Φ, P, h⟩ := exists_isDiagramTube hX
  obtain ⟨Φ', P', h'⟩ := exists_isDiagramTube hX'
  have := h.compactSpace
  have := h'.compactSpace
  have := h.isTrisection.connectedSpace
  have := h'.isTrisection.connectedSpace
  obtain ⟨f, N, f', N', hf, hfN, hf', hfN', hR⟩ := exists_areSlideRelated_of_isDiagramOf hX hX'
  exact hrig _ _ hf hfN hf' hfN' hR

end HandleCalculus

end
