/-
The alternating sums of graph schemes, which generate the clasper filtration of 3-manifolds.
-/
import Canon.Clasper.YFiltration

/-!
# The alternating sums of graph schemes

Surgery on the members of a graph scheme in a 3-manifold, a finite family of disjoint connected
graph claspers, gives one manifold for each subfamily. The alternating sums of these manifolds over
the schemes of degree `k` generate the step `k` of the clasper filtration.

## Main definition

* `Published2.Clasper.schemeBrackets M k`: the set of these alternating sums.
-/

namespace Published2.Clasper

open _root_.Clasper

/-- The **alternating sums** `[N, S]` of the graph schemes `S` of degree `k` in the closed oriented
3-manifolds `N` that are `Y_1`-equivalent to `M`. A graph scheme is a finite family of connected
allowable graph claspers with disjoint regular neighbourhoods, its degree is the total number of
nodes, and `[N, S]` is the sum of the terms `(-1)^|T| [N_T]` over the subfamilies `T` of `S`, where
`N_T` is the result of surgery on the members of `T`. The sums are elements of the free abelian
group on the classes of the manifolds `Y_1`-equivalent to `M`.

See more: habiro-claspers p.74
Convention: the schemes lie in every manifold `Y_1`-equivalent to `M`, as in `Clasper.yFiltration`, which these sums generate; the source's wording has them in `M`. -/
def schemeBrackets (M : BordismB.ClosedOrientedManifold 3) (k : ℕ) :
    Set (FreeAbelianGroup (YClass M)) :=
  {x | IsSchemeBracket M k x}

end Published2.Clasper
