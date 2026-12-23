/-
Forests and trees on the corners of a convex polygon whose edges do not cross.
-/
import Canon.FareySet.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Order.Circular.ZMod

/-!
# Noncrossing forests and trees

The vertices are the `n` corners of a convex polygon, numbered around the boundary, and the edges
are straight segments, so a graph on `0, …, n - 1` is embedded in the plane when no two of its edges
cross, that is, when the ends of one edge never separate the ends of another edge.

* `Published.Combinatorics.IsNoncrossingForest G`: the graph `G` on `n` points is a noncrossing
  forest.
* `Published.Combinatorics.IsNoncrossingTree G`: the graph `G` on `n` points is a noncrossing tree.
-/

namespace Published.Combinatorics

variable {n : ℕ}

/-- A graph on the `n` corners of a convex polygon is a noncrossing forest when it has no cycle and
no two of its edges, drawn as straight segments, cross.

See more: hks-6-strand-braid p.11
Convention: the source's vertices, the n-th roots of unity, are numbered 0, …, n - 1 around the circle, and a forest is embedded when no two edges are linked pairs in this cyclic order. -/
def IsNoncrossingForest (G : SimpleGraph (Fin n)) : Prop :=
  G.IsAcyclic ∧ ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, ¬ FareySet.Crosses e f

/-- A noncrossing tree on the `n` corners of a convex polygon is a noncrossing forest with exactly
one connected component.

See more: hks-6-strand-braid p.11 -/
def IsNoncrossingTree (G : SimpleGraph (Fin n)) : Prop :=
  IsNoncrossingForest G ∧ G.Connected

end Published.Combinatorics
