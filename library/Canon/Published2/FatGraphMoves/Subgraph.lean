import Canon.Published2.FatGraph.Face
import Canon.Published2.Graph.Core
import Canon.Published2.GraphMap.Basic

/-!
# Subgraphs that can be collapsed

The subgraphs of a graph whose components can be collapsed to vertices.  Some of the vertices may be
marked, as the places of marked points of a surface on which the graph lies.

## Main definitions

* `Published2.FatGraphMoves.IsSubgraph Γ S`: the oriented edges `S` form a subgraph of the graph
  `Γ`.
* `Published2.FatGraphMoves.component Γ S x`: the vertices of the component of `x` in this subgraph.
* `Published2.FatGraphMoves.IsInvariant f S`: the map `f` carries the subgraph into itself.
* `Published2.FatGraphMoves.IsContractible Γ P S`: the subgraph is a forest that joins no two marked
  vertices.
* `Published2.FatGraphMoves.IsCollapsible Γ P S`: each component of the subgraph is a tree with at
  most one marked vertex, or its only circle runs around a face and it has no marked vertex.

## See more

* V. Godin, *The unstable integral homology of the mapping class groups of a surface with boundary*
* M. Bestvina, M. Handel, *Train-tracks for surface homeomorphisms*
-/

namespace Published2.FatGraphMoves

variable {V L : Type*}

/-- The set `S` of oriented edges is a subgraph of the graph `Γ`: with every oriented edge it
contains the reverse of that edge.

See more: V. Godin, The unstable integral homology of the mapping class groups of a surface with boundary, Section 2
Convention: a subgraph is given by its edges, and every vertex of the graph belongs to it. -/
def IsSubgraph (Γ : LinkGraph V L) (S : Set L) : Prop :=
  ∀ e ∈ S, Γ.reverse e ∈ S

/-- The component of the vertex `x` in the subgraph with the oriented edges `S`: the vertices to
which an edge path in the subgraph leads from `x`.

Original citation: Serre, Trees.
See more: Everitt, Galois theory, graphs and free groups, arXiv:math/0606326, Section 1.1. -/
def component (Γ : LinkGraph V L) (S : Set L) (x : V) : Set V :=
  {y | ∃ p, Graph.IsEdgePath Γ x p y ∧ ∀ e ∈ p, e ∈ S}

/-- The subgraph with the oriented edges `S` is invariant under the map `f` of the graph to itself:
the path over which `f` runs along an edge of the subgraph stays in the subgraph.

See more: M. Bestvina, M. Handel, Train-tracks for surface homeomorphisms, Section 1 -/
def IsInvariant {Γ : LinkGraph V L} (f : GraphMap Γ Γ) (S : Set L) : Prop :=
  ∀ e ∈ S, ∀ e' ∈ f.onEdge e, e' ∈ S

/-- The oriented edges `S` form a subgraph of `Γ` that can be contracted when the vertices in `P`
are marked: a forest, in which every closed edge path that does not backtrack has length zero, such
that no tree of the forest contains two marked vertices.

See more: V. Godin, The unstable integral homology of the mapping class groups of a surface with boundary, Section 2 -/
structure IsContractible (Γ : LinkGraph V L) (P : Set V) (S : Set L) : Prop where
  isSubgraph : IsSubgraph Γ S
  eq_nil : ∀ x p, Graph.IsEdgePath Γ x p x → Graph.IsReduced Γ p → (∀ e ∈ p, e ∈ S) → p = []
  subsingleton : ∀ x, (component Γ S x ∩ P).Subsingleton

/-- The oriented edges `S` form a subgraph of the fat graph `Γ` that can be collapsed when the
vertices in `P` are marked.  Each component of the subgraph is of one of two kinds.  Either it is a
tree, its core is empty, and it contains at most one marked vertex.  Or it contains no marked vertex
and only one circle, its core, and this circle is peripheral: it is the boundary walk of a face, and
passes no vertex twice.

See more: M. Bestvina, M. Handel, Train-tracks for surface homeomorphisms, Section 1
Convention: the surface has a puncture or a marked point in each face and at each marked vertex; if every vertex of valency one is marked, the components that can be collapsed are those in discs with at most one of them. -/
structure IsCollapsible (Γ : FatGraph V L) (P : Set V) (S : Set L) : Prop where
  isSubgraph : IsSubgraph Γ.toLinkGraph S
  tree_or_circle : ∀ x,
    (Graph.core Γ.toLinkGraph {e ∈ S | Γ.source e ∈ component Γ.toLinkGraph S x} = ∅ ∧
      (component Γ.toLinkGraph S x ∩ P).Subsingleton) ∨
    (component Γ.toLinkGraph S x ∩ P = ∅ ∧ ∃ i,
      Set.InjOn Γ.target {e | FatGraph.faceOf Γ e = FatGraph.faceOf Γ i} ∧
      Graph.core Γ.toLinkGraph {e ∈ S | Γ.source e ∈ component Γ.toLinkGraph S x} =
        {e | FatGraph.faceOf Γ e = FatGraph.faceOf Γ i ∨
          FatGraph.faceOf Γ (Γ.reverse e) = FatGraph.faceOf Γ i})

end Published2.FatGraphMoves
