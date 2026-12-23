import Canon.PrincipalGraph.Pointed

/-!
# The Haagerup pair of graphs

The two pointed graphs that the Haagerup subfactor, of index `(5 + √13) / 2`, has as principal and
dual principal graph. Both are trees; vertices are numbered, and each docstring gives the
dictionary with the labels of the paper of Asaeda and Haagerup.
-/

namespace PointedGraph

/-- The first graph of the Haagerup pair. It has ten vertices: a centre, numbered `3`, from which
three arms with three edges each issue, namely `3 - 2 - 1 - 0`, `3 - 4 - 5 - 6` and
`3 - 7 - 8 - 9`. The base vertex is `0`, the far end of the first arm. In the labels of the paper,
`0, 1, 2, 3` are `∗, a, b, c`, then `4, 5, 6` are `b_σ, a_σ, ∗_σ` and `7, 8, 9` are
`b_σ², a_σ², ∗_σ²`.

See more: asaeda-haagerup-exotic-subfactors p.3, asaeda-haagerup-exotic-subfactors p.7 -/
def haagerup : PointedGraph (Fin 10) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 10 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (3, 7), (7, 8), (8, 9)]) 0

/-- The second graph of the Haagerup pair. It has eight vertices: the path `0 - 1 - 2 - 3 - 4`,
one more leaf `5` joined to `3`, and two more leaves `6` and `7` joined to `4`. The base vertex
is `0`. In the labels of the paper, `0, 1, 2, 3, 4` are `1, a, 2, c, 4`, the leaf `5` is `3`, and
`6, 7` are `a_σ, a_σ²`.

See more: asaeda-haagerup-exotic-subfactors p.3 -/
def haagerupDual : PointedGraph (Fin 8) :=
  ofSimpleGraph (SimpleGraph.fromRel fun v w : Fin 8 =>
    (v, w) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (3, 5), (4, 6), (4, 7)]) 0

end PointedGraph
