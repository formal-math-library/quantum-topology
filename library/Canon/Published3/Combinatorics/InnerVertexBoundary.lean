/-
The inner vertex boundary of a set of vertices of a graph.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The inner vertex boundary

The inner vertex boundary of a set `Ω` of vertices of a graph separates the rest of `Ω` from the
complement of `Ω`.  For the Cayley graph of a group its size compared with that of `Ω` decides the
isoperimetry and the amenability of the group.

## Main definitions

* `Published3.innerVertexBoundary G Ω`: the inner vertex boundary of `Ω` in the graph `G`.
-/

namespace Published3

/-- The **inner vertex boundary** of a set `Ω` of vertices of a graph: the vertices of `Ω` that
have a neighbour outside `Ω`.

See more: standard textbooks -/
def innerVertexBoundary {V : Type*} (G : SimpleGraph V) (Ω : Set V) : Set V :=
  {v ∈ Ω | ∃ w, G.Adj v w ∧ w ∉ Ω}

end Published3
