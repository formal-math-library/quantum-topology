import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Order.Lattice.Nat

/-!
# The mutation of c-vectors

The c-vectors of a seed of a cluster algebra are the rows of an integer matrix `C`, which starts as
the identity matrix at a chosen seed and changes together with the exchange matrix `ε` when the
seed is mutated.

## Main definition

* `Published.Cluster.mutateCVectors ε C k`: the matrix of the c-vectors after a mutation at `k`.
-/

namespace Published.Cluster

/-- The matrix of c-vectors after the mutation at `k` of a seed with the exchange matrix `ε` and
the matrix `C`, whose rows are the c-vectors: the row `k` of `C` changes sign, and every other row
`i` gains `max (s * ε_ik) 0` times the row `k`, where `s` is the sign of the row `k`. The sign is
taken entry by entry; the nonzero entries of a c-vector all have the same sign.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.51 -/
def mutateCVectors {I J : Type*} [DecidableEq I] (ε : Matrix I I ℤ) (C : Matrix I J ℤ) (k : I) :
    Matrix I J ℤ :=
  Matrix.of fun i j =>
    if i = k then -C k j else C i j + max ((C k j).sign * ε i k) 0 * C k j

end Published.Cluster
