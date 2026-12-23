import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Pointed graphs

Principal graphs of subfactors are graphs with a distinguished vertex, and two vertices may be
joined by several edges. This file holds the carrier for such graphs and the relation of being
isomorphic as pointed graphs.

## Main definitions

* `PointedGraph V`: edge counts on the vertex type `V`, with a base vertex.
* `PointedGraph.Isomorphic`: some bijection of vertices keeps edge counts and base vertices.
* `PointedGraph.ofSimpleGraph`: a simple graph of Mathlib with a chosen vertex.
-/

universe u v

/-- A pointed (rooted) multigraph on the vertex type `V`. The number `adj v w` counts the edges
joining `v` and `w`; it does not depend on the order of the two vertices, because edges have no
direction; and `base` is the distinguished vertex. The adjacency matrix is `Matrix.of adj`.

See more: standard textbooks
Convention: a loop at `v` counts once in `adj v v`. -/
structure PointedGraph (V : Type u) where
  /-- The number of edges joining two vertices. -/
  adj : V → V → ℕ
  /-- Edges have no direction. -/
  adj_comm : ∀ v w, adj v w = adj w v
  /-- The distinguished vertex. -/
  base : V

namespace PointedGraph

variable {V : Type u} {W : Type v}

/-- Two pointed graphs are isomorphic when some bijection between their vertex types carries the
base vertex to the base vertex and keeps the number of edges between any two vertices.

See more: standard textbooks -/
def Isomorphic (G : PointedGraph V) (H : PointedGraph W) : Prop :=
  ∃ e : V ≃ W, e G.base = H.base ∧ ∀ v w, H.adj (e v) (e w) = G.adj v w

/-- A simple graph with a chosen vertex, seen as a pointed graph: adjacent vertices are joined
by exactly one edge, and the edge counts are the entries of Mathlib's adjacency matrix. -/
def ofSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] (b : V) : PointedGraph V where
  adj := G.adjMatrix ℕ
  adj_comm v w := G.isSymm_adjMatrix.apply w v
  base := b

end PointedGraph
