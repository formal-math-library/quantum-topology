/-
A presentation by a link with dots gives a node presented by that link.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Function
import Canon.Lemmas.HandleCalculus.Proofs.Presentation.Node
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Presentation.DottedNode

/-!
# The node of a presentation by a link with dots

A closed four-manifold presented by a link with dots has a Morse function with a node whose level
is presented by that link, the dots as split unknots and the other components as the tubes.

## Main results

* `HandleCalculus.exists_node_of_isDottedPresentation`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink ClosedOrientedManifold)

namespace HandleCalculus

/-- **A presentation by a link with dots gives a node presented by it.** -/
theorem exists_node_of_isDottedPresentation {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [CompactSpace M]
    {o : Manifold.Orientation (𝓡 4) M} {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {d : Set (Fin n)} (h : Kirby.IsDottedPresentation L d M o) :
    ∃ (f : M → ℝ) (N : Cerf.Node M) (Y : ClosedOrientedManifold 3) (j : Y.carrier → M)
      (T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier) (F K : SpatialFramedLink)
      (e : Fin N.count ≃ Fin K.numComponents) (hFK : F.IsApart K) (ε : Fin n → Bool)
      (a : Fin n ≃ Fin (F.join K hFK).numComponents),
      Canon.IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧ IsLevelCopy N o Y j ∧
        (∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t) ∧
        IsPairPresentation Y T F K e ∧ F.linkingMatrix = 0 ∧
        SpatialModel ⟨L.toLink.reorient ε, L.framing⟩ (F.join K hFK) a ∧
        ∀ i, i ∈ d ↔ (a i).val < F.numComponents := by
  obtain ⟨T, c, ε, m, k, fN, a, hf, ha, hdot, hlk, ⟨D⟩⟩ := Presentation.exists_data h
  obtain ⟨f, X, φ, g, μ, ν, ρ, H⟩ := D.exists_nodeField
  obtain ⟨N, e, P, hN, -, hlevel, hcut, hP, hper, hPd, hPi, hoff, hclear, htube, hend⟩ :=
    H.exists_node
  obtain ⟨Y, j, τ, F, G, e', hFG, b, q, hrest⟩ := D.exists_pairPresentation hf ha hdot hlk
    (Cerf.IsNodeOf.isRegular hN) H.isCutData H.near (δ := 1 / 10) (by norm_num) hlevel hcut e P hP hper hPd hPi
    hoff hclear htube hend (by norm_num)
  exact ⟨f, N, Y, j, τ, F, G, e', hFG, b, q, H.isMorse, hN, hrest⟩

end HandleCalculus

end
