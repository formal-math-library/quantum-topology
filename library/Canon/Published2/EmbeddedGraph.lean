import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# Graphs embedded in a surface and their faces

A graph embedded in a space has points of the space as vertices and arcs in the space as edges. It
is thus a graph in Mathlib's sense whose vertices are points and whose edges are sets of points.
Loops and parallel edges are allowed. The components of the complement are the faces; in a surface
one asks which of them are discs.

## Main definitions

* `Published2.EmbeddedGraph.IsEmbedded G`: the edges of `G` are arcs that meet only in vertices.
* `Published2.EmbeddedGraph.carrier G`: the set of points on `G`.
* `Published2.EmbeddedGraph.faces G`: the components of the complement.
* `Published2.EmbeddedGraph.IsTwoCell G`: the faces are open discs.
* `Published2.EmbeddedGraph.IsClosedTwoCell G F`: the face `F` is the inside of a closed disc.
-/

open Set Metric Graph unitInterval

namespace Published2.EmbeddedGraph

variable {X : Type*} [TopologicalSpace X]

/-- A finite graph is **embedded** in the space `X` when its vertices are points of `X` and each
edge is a simple arc in `X` between its two ends, or a simple closed curve through its end if it is
a loop, which meets the vertices in its ends only and the other edges in vertices only.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358, Section
23.2, Glossary (graph embedding, face)
Convention: graphs are finite and may have loops and parallel edges; an edge is the set of its points, without a direction. -/
structure IsEmbedded (G : Graph X (Set X)) : Prop where
  /-- There are finitely many vertices. -/
  finite_vertexSet : V(G).Finite
  /-- There are finitely many edges. -/
  finite_edgeSet : E(G).Finite
  /-- An edge is a simple arc between its ends, closed if these agree. -/
  exists_path : ∀ ⦃e x y⦄, G.IsLink e x y →
    ∃ γ : Path x y, range γ = e ∧ InjOn γ (Ico 0 1) ∧ InjOn γ (Ioc 0 1)
  /-- An edge passes through no vertex but its ends. -/
  eq_or_eq_of_mem : ∀ ⦃e x y z⦄, G.IsLink e x y → z ∈ V(G) → z ∈ e → z = x ∨ z = y
  /-- Two edges meet in vertices only. -/
  inter_subset : ∀ ⦃e f⦄, e ∈ E(G) → f ∈ E(G) → e ≠ f → e ∩ f ⊆ V(G)

/-- The set of points of the space that lie on the graph: its vertices and the points of its edges.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358, Section
23.2, Glossary (graph embedding, face) -/
def carrier (G : Graph X (Set X)) : Set X :=
  V(G) ∪ ⋃₀ E(G)

/-- The **faces** of a graph in a space: the connected components of the complement of the graph.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358, Section
23.2, Glossary (graph embedding, face) -/
def faces (G : Graph X (Set X)) : Set (Set X) :=
  connectedComponentIn (carrier G)ᶜ '' (carrier G)ᶜ

/-- A graph is **2-cell embedded**, or cellularly embedded, in the surface `X` when it is embedded
and each face is homeomorphic to an open disc.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Colin de Verdière, Computational topology of graphs on surfaces, arXiv:1702.05358, Section
23.2, Glossary (cellular embedding); Chmutov, Topological Tutte polynomial, arXiv:1708.08132, §2;
Cimasoni, Reshetikhin, Dimers on surface graphs and spin structures. I, arXiv:math-ph/0608070 -/
structure IsTwoCell (G : Graph X (Set X)) : Prop extends IsEmbedded G where
  /-- Each face is an open disc. -/
  nonempty_homeomorph : ∀ F ∈ faces G, Nonempty (F ≃ₜ ball (0 : ℂ) 1)

/-- The face `F` of a graph in the surface `X` is a **closed 2-cell** when it is the inside of a
closed disc embedded in `X`. The rim of the disc then lies on the graph.

Original citation: Mohar, Thomassen, Graphs on Surfaces.
See more: Ellingham and Zha, Partial duality and closed 2-cell embeddings, arXiv:1501.06043, Section 1;
Chmutov, Topological Tutte polynomial, arXiv:1708.08132; Garza-Vargas, Hubard, Polytopality of
Maniplexes, arXiv:1604.01164 -/
def IsClosedTwoCell (G : Graph X (Set X)) (F : Set X) : Prop :=
  F ∈ faces G ∧ ∃ φ : closedBall (0 : ℂ) 1 → X, Topology.IsEmbedding φ ∧
    φ '' {z | (z : ℂ) ∈ ball 0 1} = F

end Published2.EmbeddedGraph
