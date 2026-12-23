import Canon.AlgebraicTopology.TQFT.ChernSimons.Lattice.Classical

/-!
# The edges of a graph, without orientation

A `LinkGraph V L` records a graph by its oriented edges, two for each edge.

## Main definitions

* `Published2.Graph.Edge Γ`: the edges of the graph `Γ`.
* `Published2.Graph.edge Γ e`: the edge on which the oriented edge `e` lies.
-/

namespace Published2.Graph

variable {V L : Type*} (Γ : LinkGraph V L)

/-- The edges of the graph `Γ` in the ordinary sense: the oriented edges, each taken to be the same
as its reverse.

See more: lllz-mathematical-theory-topological p.15 -/
def Edge : Type _ :=
  Quot fun e e' : L => e' = Γ.reverse e

/-- The edge on which the oriented edge `e` lies. -/
def edge (e : L) : Edge Γ :=
  Quot.mk _ e

end Published2.Graph
