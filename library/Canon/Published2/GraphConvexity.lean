/-
Local convexity of sets of vertices of a graph.
-/
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Locally convex sets of vertices

A set of vertices of a graph is convex when it contains every shortest path between two of its
members.  Local convexity asks this only for members at distance two.  In many classes of graphs,
among them the median graphs, the two notions agree for sets that span a connected subgraph.

## Main definitions

* `Published2.GraphConvexity.IsLocallyConvex G S`: the set `S` of vertices of `G` is locally convex.
-/

namespace Published2.GraphConvexity

/-- A set `S` of vertices of a graph is **locally convex** when it contains every vertex on a
shortest path between two of its members at distance two: these vertices are the common neighbours
of the two.

See more: standard textbooks
See more: Charney, Martin, Morris-Wright, Acylindrical hyperbolicity for Artin groups with a visual
splitting, arXiv:2404.11393, Definition 3.13 (after Bandelt, Chepoi, 2008)
Convention: a locally convex set may be empty or disconnected. -/
def IsLocallyConvex {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.edist u v = 2 → G.commonNeighbors u v ⊆ S

end Published2.GraphConvexity
