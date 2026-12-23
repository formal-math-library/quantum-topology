import Canon.Clasper.Graph.Sanity
import Canon.Published2.GraphClasper.ForLink

/-!
# Tests for claspers for a link

The surface of a graph clasper is a clasper for a set exactly when it is the surface of a graph
clasper for this set; it is one for its own link and for the empty link; the link misses the leaves,
the nodes and the edges, and crosses the disk-leaves in finitely many points; two discs joined by a
band are a clasper for two lines through the discs, but not for a line through the band.
-/

namespace Published2.GraphClasper.ForLinkSanity

open scoped Manifold ContDiff
open _root_.Clasper

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M} {γ γ' : Set M}

/-- The surface of a clasper is a clasper for `γ'` exactly when some graph clasper for `γ'` consists
of the same leaves, disk-leaves, nodes and edges. -/
theorem isFor_iff (G : _root_.Clasper.GraphClasper o γ) :
    IsFor G γ' ↔ ∃ (G' : _root_.Clasper.GraphClasper o γ') (hl : G'.numLeaves = G.numLeaves)
      (hd : G'.numDiskLeaves = G.numDiskLeaves) (hn : G'.numNodes = G.numNodes)
      (he : G'.numEdges = G.numEdges), (∀ l, G'.leaf l = G.leaf (Fin.cast hl l)) ∧
      (∀ d, G'.diskLeaf d = G.diskLeaf (Fin.cast hd d)) ∧
      (∀ v, G'.node v = G.node (Fin.cast hn v)) ∧ ∀ e, G'.edge e = G.edge (Fin.cast he e) := by
  refine ⟨fun h => ⟨⟨_, _, _, _, G.leaf, G.diskLeaf, G.node, G.edge, h⟩, rfl, rfl, rfl, rfl,
    fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  obtain ⟨nl, nd, nn, ne, leaf, diskLeaf, node, edge, -⟩ := G
  rintro ⟨⟨nl', nd', nn', ne', leaf', diskLeaf', node', edge', h⟩, hl, hd, hn, he, h1, h2, h3, h4⟩
  dsimp only at hl hd hn he
  subst hl hd hn he
  obtain rfl : leaf' = leaf := funext h1
  obtain rfl : diskLeaf' = diskLeaf := funext h2
  obtain rfl : node' = node := funext h3
  obtain rfl : edge' = edge := funext h4
  exact h

/-- A graph clasper is a clasper for its own link. -/
theorem isFor_self (G : _root_.Clasper.GraphClasper o γ) : IsFor G γ := G.exists_atlas'

/-- Every graph clasper is one for the empty link. -/
theorem isFor_empty (G : _root_.Clasper.GraphClasper o γ) : IsFor G ∅ := by
  obtain ⟨ends, twist, χ, h1, h2, h3, h4, h5, h6, h7, -, -, -⟩ := G.exists_atlas'
  exact ⟨ends, twist, χ, h1, h2, h3, h4, h5, h6, h7, fun _ _ _ => id, fun _ _ _ => id,
    fun _ => ⟨∅, by simp, by simp⟩⟩

/-- The link misses the leaves, the nodes and the edges, and it crosses each disk-leaf in finitely
many points. -/
theorem disjoint_of_isFor {G : _root_.Clasper.GraphClasper o γ} (h : IsFor G γ') :
    (∀ l, Disjoint (G.leaf l) γ') ∧ (∀ v, Disjoint (G.node v) γ') ∧
      (∀ e, Disjoint (G.edge e) γ') ∧ ∀ d, (G.diskLeaf d ∩ γ').Finite :=
  let G' : _root_.Clasper.GraphClasper o γ' :=
    ⟨_, _, _, _, G.leaf, G.diskLeaf, G.node, G.edge, h⟩
  ⟨G'.leaf_disjoint, G'.node_disjoint, G'.edge_disjoint, G'.diskLeaf_inter_finite⟩

end General

/-- Example. Two discs joined by a band, as a clasper for a set `γ`, are also a clasper for two
lines that cross the discs in their centres. -/
theorem isFor_edgeTree_stdLines (γ : Set (ℝ × ℂ)) (hγ) : IsFor (edgeTree γ hγ) stdLines :=
  stdTree.exists_atlas'

/-- Non-example. They are not a clasper for a line that crosses the band. -/
theorem not_isFor_edgeTree_line (γ : Set (ℝ × ℂ)) (hγ) :
    ¬ IsFor (edgeTree γ hγ) {p | p.2 = 5 / 2} := by
  intro h
  have h1 : ((0 : ℝ), (5 / 2 : ℂ)) ∈ stdBand := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> norm_num
  exact Set.disjoint_left.1 ((disjoint_of_isFor h).2.2.1 (0 : Fin 1)) h1 rfl

end Published2.GraphClasper.ForLinkSanity
