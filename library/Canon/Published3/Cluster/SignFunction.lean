/-
The sign function of a bipartition.
-/
import Mathlib.Algebra.Ring.Int.Units

/-!
# The sign function of a bipartition

The vertices of a bipartite graph, such as a Dynkin diagram, fall into two parts without inner
edges. Fomin and Zelevinsky tell the parts apart by signs.

## Main definition

* `Published3.Cluster.signFunction P`: the sign function of the bipartition with the positive
  part `P`.
-/

namespace Published3.Cluster

/-- The **sign function** of a partition of a set `I` into two parts `P = I₊` and `I₋`: it is `1` on
`P` and `-1` on the other part.

See more: fomin-zelevinsky-cluster-algebras-ii p.14
See more: hernandez-leclerc-cluster-algebras-quantum p.10
Convention: the positive part is an argument, any set of vertices; in the source the parts are those of a bipartite Coxeter graph, which are determined up to their names. Hernandez and Leclerc take `I₀` as the positive part. -/
def signFunction {I : Type*} (P : Set I) [DecidablePred (· ∈ P)] (i : I) : ℤˣ :=
  if i ∈ P then 1 else -1

end Published3.Cluster
