import Canon.PrincipalGraph.Dynkin

/-!
# Extended and infinite Dynkin diagrams

The simply laced extended Dynkin diagrams are the cycles `Ã_n`, the trees `D̃_n` and the three
trees `Ẽ₆`, `Ẽ₇`, `Ẽ₈`. Next to them stand three infinite diagrams: the paths `A_∞` and `A_{∞,∞}`
with one and with no end, and the forked path `D_∞`. Together they are the connected graphs of
norm two, hence the candidates for principal graphs of subfactors of index four.

## Main definitions

* `Published3.IsExtendedDynkinDiagram`: a graph is one of the extended Dynkin diagrams.
* `Published3.IsInfiniteDynkinDiagram`: a graph is one of the three infinite diagrams.
-/

universe u

namespace Published3

open PointedGraph

variable {V : Type u}

/-- The underlying graph of `G` is a simply laced extended (affine) Dynkin diagram: the cycle
`Ã_n` on `n + 1` vertices with `n ≥ 1` (a double edge for `n = 1`), the path `D̃_n` forked at both
ends, on `n + 1` vertices with `n ≥ 4`, or one of the trees `Ẽ₆`, `Ẽ₇` and `Ẽ₈`. The base vertex of
`G` plays no role.

See more: jones-morrison-snyder-index-5 p.20
See more: banica-principles-operator-algebras p.372
Convention: the cycles with an odd number of vertices, which are not bipartite and so are no principal graphs, are counted among the diagrams. -/
def IsExtendedDynkinDiagram (G : PointedGraph V) : Prop :=
  (∃ n, 1 ≤ n ∧ G.UnderlyingIsomorphic (affineDynkinA n)) ∨
    (∃ n, 4 ≤ n ∧ G.UnderlyingIsomorphic (affineDynkinD n)) ∨
    G.UnderlyingIsomorphic affineDynkinE6 ∨ G.UnderlyingIsomorphic affineDynkinE7 ∨
    G.UnderlyingIsomorphic affineDynkinE8

/-- The underlying graph of `G` is one of the three infinite Dynkin diagrams: the one-sided
infinite path `A_∞`, the two-sided infinite path `A_{∞,∞}`, or the one-sided infinite path `D_∞`
forked at its end. The base vertex of `G` plays no role.

See more: banica-principles-operator-algebras p.372
See more: jones-morrison-snyder-index-5 p.20 -/
def IsInfiniteDynkinDiagram (G : PointedGraph V) : Prop :=
  G.UnderlyingIsomorphic dynkinAInfty ∨ G.UnderlyingIsomorphic dynkinAInftyInfty ∨
    G.UnderlyingIsomorphic dynkinDInfty

end Published3
