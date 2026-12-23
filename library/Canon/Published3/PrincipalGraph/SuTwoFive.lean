import Canon.PrincipalGraph.Pointed

/-!
# The principal graph of the subfactor of `SU(2)` at level five

Between the indices `5` and `3 + √5` there are just two subfactor planar algebras beyond the
Temperley–Lieb–Jones ones.  One of them comes from the representation of dimension three of
quantum `SU(2)` at level five.  This file holds its principal graph, which is also its dual
principal graph.

## Main definitions

* `Published3.suTwoFiveGraph`: the graph, with its base vertex.
-/

namespace Published3

/-- The principal graph of the subfactor of index about `5.04892` that comes from the
three-dimensional representation of quantum `SU(2)` at level five.  It has six vertices.  The base
vertex `0` is joined to the vertex `1`, this one to the two vertices `2` and `3` at distance two
from the base, and at distance three there are the vertex `4`, joined to `2` alone, and the vertex
`5`, joined to both.

See more: amp-classification-subfactors-index p.75
See more: jones-morrison-snyder-index-5 p.37
Convention: the first source codes the graph level by level and the second draws it; the vertices are numbered level by level in the order of the code. -/
def suTwoFiveGraph : PointedGraph (Fin 6) :=
  .ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 6 =>
    (v, w) ∈ [(0, 1), (1, 2), (1, 3), (2, 4), (2, 5), (3, 5)]) 0

end Published3
