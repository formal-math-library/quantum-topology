import Mathlib.Combinatorics.Graph.Delete
import Mathlib.Combinatorics.Graph.Maps

/-!
# Contraction of an edge of a multigraph

For an edge `e` of a multigraph `G` (Mathlib's `Graph α β`, in which loops and parallel edges are
allowed) this file defines the graph `G / e`, in which the two ends of `e` have become one vertex
and `e` itself is gone. Its vertices are the classes of vertices of `G` for the identification of
the two ends of `e`.
-/

namespace Published2.Multigraph

variable {α β : Type*}

/-- The multigraph `G / e` obtained from `G` by **contracting the edge** `e`: the two ends of `e`
are identified and `e` is removed. The other edges stay, with the images of their ends, so an
edge parallel to `e` becomes a loop.

Nothing is identified when `e` is a loop, and `G / e` is then `G` without `e`.

See more: ellis-monaghan-merino-tutte p.3
Convention: a vertex of `G / e` is a class of vertices of `G`, the ends of `e` forming one class; if `e` is not an edge of `G`, the graph is unchanged. -/
def contract (G : Graph α β) (e : β) : Graph (Quot (G.IsLink e)) β :=
  (G.map (Quot.mk (G.IsLink e))).deleteEdges {e}

end Published2.Multigraph
