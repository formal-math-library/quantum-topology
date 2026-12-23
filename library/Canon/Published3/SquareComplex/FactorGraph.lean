/-
The factor trees of a square complex with horizontal and vertical edges.
-/
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# The factor trees of a square complex

In a VH-complex, a square complex whose edges are horizontal or vertical in such a way that the two
kinds alternate around every square, all edges of one kind can be collapsed to points. For the
universal cover of a non-positively curved complex what remains is a tree, and the cover embeds in
the product of the two trees that arise in this way.

## Main definitions

* `Published3.SquareComplex.factorGraph W B`: the graph that is left when the edges of `B` are
  collapsed.
-/

namespace Published3.SquareComplex

variable {X : Type*}

/-- The graph that arises from the edges of a square complex when all edges of one kind are
collapsed. The set `X` consists of the vertices, `W` and `B` are the graphs of the edges of the two
kinds, and those of `B` are collapsed: the vertices of the new graph are the connected components of
`B`, and two of them are adjacent when an edge of `W` joins them. If `W` and `B` are the horizontal
and the vertical edges of the universal cover of a non-positively curved VH-complex, this is a tree,
the horizontal factor of the product of two trees in which the cover lies.

See more: standard notion (D. T. Wise, Complete square complexes, Comment. Math. Helv. 82, 2007) -/
def factorGraph (W B : SimpleGraph X) : SimpleGraph B.ConnectedComponent :=
  W.map B.connectedComponentMk

end Published3.SquareComplex
