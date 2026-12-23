import Canon.Published2.GraphMap.Basic

/-!
# Strands of a map of graphs

A map of graphs runs along an edge over a path of several edges.  If the edge is cut into as many
pieces as the path has edges, each piece lies over one edge.

## Main definitions

* `Published2.GraphMap.Strand f`: the strands of `f`, the pieces of the oriented edges.
* `Published2.GraphMap.over f s`: the oriented edge over which `f` runs along the strand `s`.
-/

namespace Published2.GraphMap

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- The strands of a map `f` of graphs: the pieces of the oriented edges, if each of them is cut
into as many pieces as the edge path over which `f` runs along it has edges.  The pieces of an
oriented edge are counted from `0`, in its direction.

See more: standard textbooks -/
@[ext]
structure Strand where
  /-- The oriented edge of which the strand is a piece. -/
  edge : L
  /-- The number of the piece. -/
  index : ℕ
  index_lt : index < (f.onEdge edge).length

/-- The oriented edge over which `f` runs along a strand: along the piece number `i` of an oriented
edge it is the edge number `i` in the path of that edge.

See more: standard textbooks -/
def over (s : f.Strand) : K :=
  (f.onEdge s.edge)[s.index]'(by have := s.index_lt; omega)

end Published2.GraphMap
