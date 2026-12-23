import Canon.Published2.GraphMap.EdgePath

/-!
# The core of a graph

A closed edge path is cyclically reduced if it does not backtrack, also not where its end meets its
start. The edges of a graph that lie on such paths form its core.

## Main definitions

* `Published2.Graph.IsCyclicallyReduced Γ p`: the closed edge path `p` is cyclically reduced.
* `Published2.Graph.core Γ A`: the core of the subgraph with the oriented edges `A`.

## See more

* J. R. Stallings, *Topology of finite graphs*
-/

namespace Published2.Graph

variable {V L : Type*} (Γ : LinkGraph V L)

/-- The closed edge path `p` is cyclically reduced: it is reduced, and its first edge is not the
reverse of its last edge.

See more: standard notion (Dicks, A graph-theoretic proof for Whitehead's second free-group algorithm,
arXiv:1706.09679, definitions on graphs and paths (after Stallings, 1983)) -/
def IsCyclicallyReduced (p : List L) : Prop :=
  (∃ x, IsEdgePath Γ x p x) ∧ IsReduced Γ p ∧
    ∀ e ∈ p.head?, ∀ e' ∈ p.getLast?, e ≠ Γ.reverse e'

/-- The core of the subgraph of `Γ` with the oriented edges `A`: the oriented edges that lie on a
cyclically reduced closed edge path in `A`.

See more: standard notion (Dicks, A graph-theoretic proof for Whitehead's second free-group algorithm,
arXiv:1706.09679, definitions on graphs and paths (after Stallings, 1983))
Convention: a subgraph and its core are given by their oriented edges; the vertices of the core are the ends of its edges. For the whole graph take for `A` all oriented edges. -/
def core (A : Set L) : Set L :=
  {e | ∃ p, IsCyclicallyReduced Γ p ∧ (∀ e' ∈ p, e' ∈ A) ∧ e ∈ p}

end Published2.Graph
