/-
Isomorphisms of graphs and of fat graphs.
-/
import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-!
# Isomorphisms of graphs and of fat graphs

## Main definitions

* `Published2.Graph.Iso Γ Δ`: the isomorphisms from the graph `Γ` to the graph `Δ`.
* `Published2.FatGraph.Iso Γ Δ`: the isomorphisms from the fat graph `Γ` to the fat graph `Δ`.
-/

namespace Published2

variable {V L W K : Type*}

/-- An **isomorphism** from the graph `Γ` to the graph `Δ`: a bijection of the vertices and a
bijection of the oriented edges that respect the reversal of the edges and the vertices at which
they end.

See more: standard textbooks -/
structure Graph.Iso (Γ : LinkGraph V L) (Δ : LinkGraph W K) where
  /-- The bijection of the vertices. -/
  onVertex : V ≃ W
  /-- The bijection of the oriented edges. -/
  onEdge : L ≃ K
  onEdge_reverse : ∀ e, onEdge (Γ.reverse e) = Δ.reverse (onEdge e)
  target_onEdge : ∀ e, Δ.target (onEdge e) = onVertex (Γ.target e)

/-- An **isomorphism** from the fat graph `Γ` to the fat graph `Δ`: an isomorphism of the graphs
that preserves the cyclic order of the edge ends at every vertex.

See more: dfkls-jones-polynomial-graphs p.3
Convention: the marks of faces that belong to the library's fat graphs need not be preserved. -/
structure FatGraph.Iso (Γ : FatGraph V L) (Δ : FatGraph W K) extends
    Graph.Iso Γ.toLinkGraph Δ.toLinkGraph where
  onEdge_next : ∀ e, onEdge (Γ.next e) = Δ.next (onEdge e)

end Published2
