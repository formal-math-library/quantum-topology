import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-!
# Edge paths in a graph

The graph is a `LinkGraph V L`: every edge carries two oriented edges, exchanged by the reversal,
and loops and multiple edges are allowed.  An edge path is a finite sequence of oriented edges,
each of which starts where the one before it ends.  The empty sequence is the path of length zero
at a vertex.

## Main definitions

* `Published2.Graph.IsEdgePath Γ x p y`: the list `p` of oriented edges is an edge path of `Γ` from
  the vertex `x` to the vertex `y`.
* `Published2.Graph.inverse Γ p`: the edge path `p` run backwards.
* `Published2.Graph.IsReduced Γ p`: the edge path `p` does not backtrack.
-/

namespace Published2.Graph

variable {V L : Type*} (Γ : LinkGraph V L)

/-- The list `p` of oriented edges is an edge path of the graph `Γ` from the vertex `x` to the
vertex `y`: its first edge starts at `x`, each further edge starts at the vertex where the one
before it ends, and its last edge ends at `y`.  The empty list is the path of length zero at `x`,
which ends at `x`.

See more: crisp-paris-solution-conjecture-tits p.4
See more: standard textbooks -/
def IsEdgePath : V → List L → V → Prop
  | x, [], y => x = y
  | x, e :: p, y => Γ.source e = x ∧ IsEdgePath (Γ.target e) p y

/-- The inverse of an edge path `p`: the reverses of its edges in the opposite order.

See more: crisp-paris-solution-conjecture-tits p.4 -/
def inverse (p : List L) : List L :=
  (p.map Γ.reverse).reverse

/-- An edge path is reduced if it does not backtrack: none of its edges is followed at once by the
reverse of that edge.

See more: crisp-paris-solution-conjecture-tits p.4
See more: standard textbooks -/
def IsReduced (p : List L) : Prop :=
  p.IsChain fun e e' => e' ≠ Γ.reverse e

end Published2.Graph
