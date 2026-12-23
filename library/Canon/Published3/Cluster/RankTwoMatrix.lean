import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Exchange matrices of rank two

The exchange tree of a cluster algebra of rank two is a line, and the exchange matrices at its
vertices differ only by their sign.

## Main definition

* `Published3.Cluster.rankTwoMatrix b c m`: the exchange matrix at the vertex `m`.
-/

namespace Published3.Cluster

/-- The **exchange matrix of a cluster algebra of rank two** at the vertex `m` of its exchange
tree, a line with the vertices `m ∈ ℤ`: it has the entries `b` and `-c` off the diagonal when `m` is
even, and the entries `-b` and `c` when `m` is odd. For `b = c = 1` the cluster algebra has the
type `A₂`.

See more: fomin-zelevinsky-cluster-algebras-i p.15
Convention: in the source `b` and `c` are both positive or both `0`; here they are any natural numbers. -/
def rankTwoMatrix (b c : ℕ) (m : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  m.negOnePow • !![0, (b : ℤ); -c, 0]

end Published3.Cluster
