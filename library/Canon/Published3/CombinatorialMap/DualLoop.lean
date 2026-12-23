import Canon.CombinatorialMap.Basic

/-!
# Combinatorial maps without dual loops

An edge of a cell decomposition of a closed surface has a face on each of its two sides, and both
may be the same face. Such an edge is crossed by a loop of the dual map. On the sphere the removal
of such an edge disconnects the graph.

## Main definitions

* `Published3.CombinatorialMap.HasNoDualLoop`: every edge lies between two different faces.
-/

namespace Published3

namespace CombinatorialMap

/-- A combinatorial map has **no dual loop** when no edge has the same face on both of its sides,
so that no edge of the dual map is a loop. On the sphere these maps are the bridgeless ones, those
whose graph has no bridge (isthmus): a bridge always has the same face on both sides, and on the
sphere only a bridge does. On other surfaces a graph without bridges can have dual loops.

Original citation: Lando, Zvonkin, Graphs on Surfaces and Their Applications.
See more: standard notion (Erickson, One-Dimensional Computational Topology, notes 9: Planar Graphs, passage on
duality; Ellingham–Zha, Partial duality and closed 2-cell embeddings, arXiv:1501.06043) -/
def HasNoDualLoop {D V E F : Type*} [Finite D] (M : CombinatorialMapB D V E F) : Prop :=
  ∀ d, M.face (M.flip d) ≠ M.face d

end CombinatorialMap

end Published3
