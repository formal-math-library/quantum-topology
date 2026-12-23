import Canon.PrincipalGraph.Pointed

/-!
# The Asaeda–Haagerup pair of graphs

The two pointed graphs that the Asaeda–Haagerup subfactor, of index `(5 + √17) / 2`, has as
principal and dual principal graph. Both are trees; vertices are numbered, and each docstring
gives the dictionary with the labels of the paper of Asaeda and Haagerup.
-/

namespace PointedGraph

/-- The first graph of the Asaeda–Haagerup pair. It has fifteen vertices: the path
`0 - 1 - ⋯ - 10`, a branch `5 - 11 - 12` at its middle vertex, and two leaves `13` and `14`
joined to `12`. The base vertex is `0`. In the labels of the paper, `0, …, 10` are
`∗, a, b, c, d, e, d̃, c̃, b̃, ã, ∗̃`, then `11, 12` are `f, g` and `13, 14` are `h, h̃`.

See more: asaeda-haagerup-exotic-subfactors p.4, asaeda-haagerup-exotic-subfactors p.9 -/
def asaedaHaagerup : PointedGraph (Fin 15) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 15 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
      (5, 11), (11, 12), (12, 13), (12, 14)]) 0

/-- The second graph of the Asaeda–Haagerup pair. It has twelve vertices: the path
`0 - 1 - ⋯ - 9`, a leaf `10` joined to `5` and a leaf `11` joined to `6`. The base vertex is `0`.
In the labels of the paper, `0, …, 9` are `1, a, 2, c, 3, e, 5, g, 6, ã`, the leaf `10` is `4`
and the leaf `11` is `c̃`.

See more: asaeda-haagerup-exotic-subfactors p.4, asaeda-haagerup-exotic-subfactors p.43 -/
def asaedaHaagerupDual : PointedGraph (Fin 12) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 12 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9),
      (5, 10), (6, 11)]) 0

end PointedGraph
