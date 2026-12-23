/-
The cuts and the cycles that the edges of a graph define for a spanning tree.
-/
import Canon.Combinatorics.Multigraph.TuttePolynomial

/-!
# Fundamental cuts and fundamental cycles

Fix a spanning tree `T` of a multigraph `G`. Without one of its edges the tree falls into two
components, and the edges of `G` between them are a cut. With one more edge of `G` the tree has one
cycle. Both sets are described by exchanges of edges: an edge of the tree can be replaced by the
edges of its cut, an edge outside the tree can replace the edges of its cycle.

## Main definitions

* `Published3.SpanningTree.fundamentalCut G T e`: the cut that an edge `e` of `T` defines.
* `Published3.SpanningTree.fundamentalCycle G T e`: the cycle that an edge `e` outside `T` defines.
-/

namespace Published3

namespace SpanningTree

open scoped Graph

variable {α β : Type*}

/-- The **fundamental cut** of the edge `e` of a spanning tree `T` of the multigraph `G`: the edges
of `G` that join the two components of `T` without `e`, that is, those with two ends that do not
reach each other in `T` once `e` is deleted. The edge `e` is one of them, and they are the edges
that can take the place of `e` in `T` so that the result is again a spanning tree.

See more: ellis-monaghan-merino-tutte p.7
Convention: the cut is given by the two components that it separates, its description by exchanges of edges is a property; for an edge `e` outside the spanning tree the set is empty. -/
def fundamentalCut (G T : Graph α β) (e : β) : Set β :=
  {f | ∃ x y, G.IsLink f x y ∧ ¬ (T.deleteEdges {e}).Reachable x y}

/-- The **fundamental cycle** of an edge `e` of the multigraph `G` outside its spanning tree `T`:
the set of the edges of the one cycle in `T` with `e` added. It is given by exchanges: an edge `f`
of `T` with `e` added lies on the cycle when a spanning tree is left after `f` is taken out.

See more: ellis-monaghan-merino-tutte p.7
Convention: the set is given by the exchanges of edges, and that it is the one cycle of `T` with `e` added is a property; the cycle is the set of its edges; a loop is a cycle of one edge; for an edge `e` of the tree the set is empty. -/
def fundamentalCycle (G T : Graph α β) (e : β) : Set β :=
  {f ∈ E(G) | f ∈ insert e E(T) ∧ (G.restrict (insert e E(T) \ {f})).IsSpanningTree G}

end SpanningTree

end Published3
