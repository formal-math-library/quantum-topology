/-
The node of a manifold of a diagram.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Basic
import Canon.Trisection.Proofs.Node.Field
import Canon.Trisection.Proofs.Node.Tubes

/-!
# The node of a diagram

A manifold of a diagram has a Morse function with a node whose level is the boundary of the first
model, in which the diagram has a level configuration, and the value of the level with the curves
of the last colour is its value with the circles of the node.

## Main results

* `HandleCalculus.exists_node_of_isDiagramOf`: the node with the configuration.
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Topology
open scoped Manifold ContDiff
open Canon (SimpleClass ClosedOrientedManifold qdim IsMorseFunction differential)

namespace HandleCalculus

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep]

/-- **A diagram of a manifold gives a node.**  Its level carries a configuration of the diagram,
it has a tube for each curve of the last colour, and for colours which agree on dual classes the
values of the level with these curves are those with its circles. -/
theorem exists_node_of_isDiagramOf {T : Trisection.Diagram}
    {X : Manifold.OrientedManifold.{0} (𝓡 4)} (hX : Trisection.IsDiagramOf T X)
    {u : SimpleClass C → k} (t : SimpleClass C ≃ SimpleClass C)
    (ht : ∀ s, Nonempty ((t s).rep ≅ (s.repᘁ : C)))
    (hv : ∀ s, qdim k (t s).rep = qdim k s.rep) (hu : ∀ s, u (t s) = u s) :
    ∃ (f : X.carrier → ℝ) (N : Cerf.Node X.carrier) (Y : ClosedOrientedManifold 3)
      (c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier) (H : Fin 2 → Set Y.carrier)
      (j : Y.carrier → X.carrier) (B : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier),
      IsMorseFunction (𝓡 4) f ∧ Cerf.IsNodeOf f N ∧ N.IsRegular ∧ N.count = T.genus ∧
        IsLevelConfiguration T Y c H ∧ IsLevelCopy N X.orientation Y j ∧
        (∀ i s, tangentMap (𝓡 3) (𝓡 4) j (B i s) = nodeBand N i s) ∧
        ∀ z, HasPairValue Y (kappaBand c) (fun _ => u) z → HasPairValue Y B (fun _ => u) z := by
  obtain ⟨Φ, piece, h⟩ := exists_isDiagramTube hX
  obtain ⟨τ, c₁, A, U, J, ψ, V, φ, p, Z, χ, hJ, hV, hZ, hle, hlt⟩ := h.exists_diagramField
  obtain ⟨N, hcut, hN, hcirc⟩ := hZ.exists_fieldNode h hJ hV hle hlt
  obtain ⟨f, hf, hps⟩ := hZ.exists_pseudoGradient
  obtain ⟨σ, -⟩ := hZ.exists_tubeCircles h hJ hV hN hcut hcirc
  obtain ⟨g, e, hd⟩ := h.exists_pieceData 0
  obtain ⟨o, c, hce, hcfg⟩ := h.exists_levelConfiguration hd.continuousOn hd.injOn hd.image_eq
    hd.isLocalDiffeomorphOn_chart hd.injOn_chart hd.mem_iff fun x r θ h0 h1 h2 h3 => by
      simpa using hd.apply_polar x r θ h0 h1 h2 h3
  have hreg : ∀ y, τ y = 0 → differential (𝓡 4) 𝓘(ℝ, ℝ) τ y ≠ 0 := fun y hy h0 => by
    have := hZ.isFlowCut.pos y hy
    rw [h0] at this
    exact lt_irrefl (0 : ℝ) this
  obtain ⟨hval, hcopy⟩ := hd.exists_levelCopy h hcfg.isLocalDiffeomorph hce hcfg.preserves
    hZ.isFlowCut.contMDiff hle hlt hreg
  obtain ⟨B, hB, hBv⟩ := hZ.exists_tubeBands h hJ hV hN hcut hcirc (hcopy N hcut)
    hcfg.isOpenEmbedding hcfg.isLocalDiffeomorph hval t ht hv hu
  exact ⟨f, N, orientedBoundary (T.k 0) o, c, _, _, B, hf, ⟨Z, χ, hps, hN⟩, hN.isRegular,
    Fin.equiv_iff_eq.1 ⟨σ⟩, hcfg, hcopy N hcut, hB, hBv⟩

end HandleCalculus

end
