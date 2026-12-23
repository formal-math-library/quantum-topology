/-
A shadow of a block decomposition.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Model.VertexModel
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Trees.PieceUnion

/-!
# A shadow of a block decomposition

Trees in the three-cells and models in the four-cells over the graphs of the vertices make up a
polyhedron with a model chart at each point onto which the union of the cells collapses.

## Main results

* `HandleCalculus.Shadow.BlockDecomposition.exists_shadow`: the polyhedron.
-/

noncomputable section

namespace HandleCalculus.Shadow

open Set Filter Topology Geometry Geometry.SimplicialComplex SpineModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W N : Set E}

namespace BlockDecomposition

/-- A block decomposition has a polyhedron with a model chart at each point, onto which the union
of the cells collapses. -/
theorem exists_shadow [FiniteDimensional ℝ E] (B : BlockDecomposition W N) :
    ∃ X : Set E, X.Nonempty ∧ X ⊆ N ∧ IsCompactPolyhedron X ∧
      (∀ x ∈ X, ∃ m ∈ shadowModels, IsLocalModel X W m x) ∧ PolyhedronCollapses N X := by
  -- charts of the discs
  have hdisc : ∀ t : Finset E, t ∈ B.simplices → t.card = 3 → ∃ ψ : (Fin 2 → ℝ) → E,
      (IsPLEmbeddingOn (Icc (-1) 1) ψ ∧ ψ '' Icc (-1) 1 = B.cell t) ∧
        (⋃ x ∈ t, B.cell {x}) ∈ 𝓝[W] (ψ 0) := fun t ht hc => by
    obtain ⟨ψ, hψ, himg, -, hn⟩ := B.exists_chart t ht 2 (by omega)
    exact ⟨ψ, ⟨hψ, himg⟩, hn 0 zero_mem_square fun i => by simp⟩
  choose! ψ hψ hψn using hdisc
  -- trees
  have htree : ∀ e : Finset E, e ∈ B.simplices → e.card = 2 →
      ∃ T, B.IsEdgeTree ψ e T := fun e he hc => B.exists_edgeTree ψ hψ he hc
  choose! T hT using htree
  -- pieces
  have hpiece : ∀ v : E, ({v} : Finset E) ∈ B.simplices → ∃ (φ : (Fin 4 → ℝ) → E) (Z : Set E),
      (IsPLEmbeddingOn (Icc (-1) 1) φ ∧ φ '' Icc (-1) 1 = B.cell {v} ∧
        ∀ t ∈ B.simplices, ({v} : Finset E) ⊂ t → B.cell t ⊆ φ '' openTop) ∧
      B.IsVertexPiece T φ v Z := fun v hv => by
    obtain ⟨φ, hφ, himg, htop, hn⟩ := B.exists_vertexChart v hv
    obtain ⟨G, hG, hGs, hGint, hG2, hG3⟩ := exists_facetComplex hT (v := v) hφ htop
    obtain ⟨Y, hY, hne, hYC, hYint, ⟨d, hd, hYd⟩, hYm, hYc⟩ :=
      exists_shadowModel hG hG2 (fun x hx => (hG3 x hx).elim fun _ h => h.2.2) hGint
    rw [hGs] at hYd hYc
    exact ⟨φ, _, ⟨hφ, himg, htop⟩,
      isVertexPiece_image hT hψ hφ himg htop hn hY hne hYC hYint hd hYd hYm hYc⟩
  choose! φ Z hφ hZ using hpiece
  exact ⟨B.pieceUnion Z, nonempty_pieceUnion hZ, pieceUnion_subset hZ,
    isCompactPolyhedron_pieceUnion hZ,
    fun x hx => exists_isLocalModel_pieceUnion hZ hT hψ closedModels_subset
      (fun v hv x hx hw => ((hZ v hv).exists_isLocalModel x hx hw).2)
      (Or.inl (by simp [shadowModels])) hφ hψn hx,
    polyhedronCollapses_pieceUnion hZ hT hψ⟩

end BlockDecomposition

end HandleCalculus.Shadow
