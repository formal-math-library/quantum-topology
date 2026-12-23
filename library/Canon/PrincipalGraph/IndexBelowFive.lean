import Canon.PrincipalGraph.Pointed

/-!
# The graphs of the exotic subfactors of index below five

Besides the Haagerup and Asaeda–Haagerup pairs, the classification of subfactors of index below
five has the extended Haagerup pair, the graph 3311 of Goodman, de la Harpe and Jones, and the
graph 2221 of Izumi.

## Main definitions

* `PointedGraph.extendedHaagerup`, `PointedGraph.extendedHaagerupDual`
* `PointedGraph.ghj3311`, `PointedGraph.izumi2221`
-/

namespace PointedGraph

/-- The first graph of the extended Haagerup pair. It has fourteen vertices: a centre, numbered
`7`, with an arm of seven edges `7 - 6 - ⋯ - 0` and two arms of three edges, `7 - 8 - 9 - 10` and
`7 - 11 - 12 - 13`. The base vertex is `0`, the far end of the long arm. It is the first graph of
the Haagerup pair with the arm at the base vertex lengthened from three edges to seven.

See more: jones-morrison-snyder-index-5 p.21
Convention: the source draws the graph; the shape is the standard one of the extended Haagerup subfactor, whose squared norm is its index. -/
def extendedHaagerup : PointedGraph (Fin 14) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 14 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10),
      (7, 11), (11, 12), (12, 13)]) 0

/-- The second graph of the extended Haagerup pair. It has twelve vertices: the path
`0 - 1 - ⋯ - 8`, one more leaf `9` joined to `7`, and two more leaves `10` and `11` joined to `8`.
The base vertex is `0`.

See more: jones-morrison-snyder-index-5 p.21
Convention: the source draws the graph; the shape is the standard one of the dual of the extended Haagerup subfactor. -/
def extendedHaagerupDual : PointedGraph (Fin 12) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 12 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (7, 9), (8, 10),
      (8, 11)]) 0

/-- The graph 3311 of the subfactor of Goodman, de la Harpe and Jones of index `3 + √3`. It has
nine vertices: a centre, numbered `3`, with four arms of `3`, `3`, `1` and `1` edges, namely
`3 - 2 - 1 - 0`, `3 - 4 - 5 - 6`, `3 - 7` and `3 - 8`. The base vertex is `0`, the far end of a
long arm.

See more: jones-morrison-snyder-index-5 p.21
Convention: the source draws the graph; its name lists the lengths of the four arms. -/
def ghj3311 : PointedGraph (Fin 9) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 9 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (3, 7), (3, 8)]) 0

/-- The graph 2221 of Izumi's subfactors of index `(5 + √21) / 2`. It has eight vertices: a
centre, numbered `2`, with four arms of `2`, `2`, `2` and `1` edges, namely `2 - 1 - 0`,
`2 - 3 - 4`, `2 - 5 - 6` and `2 - 7`. The base vertex is `0`, the far end of a long arm.

See more: jones-morrison-snyder-index-5 p.21
Convention: the source draws the graph; its name lists the lengths of the four arms. -/
def izumi2221 : PointedGraph (Fin 8) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 8 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (2, 5), (5, 6), (2, 7)]) 0

end PointedGraph
