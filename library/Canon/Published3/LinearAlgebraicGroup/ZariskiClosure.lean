/-
The Zariski closure of a group of invertible matrices.
-/
import Canon.LinearAlgebraicGroup.Basic

/-!
# Zariski closures of groups of matrices

Every group of invertible matrices is contained in a smallest algebraic group, its Zariski closure.

## Main definition

* `Published3.LinearAlgebraicGroup.zariskiClosure G`: the Zariski closure of `G`.
-/

open scoped Topology

namespace Published3.LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [Field K] [Infinite K]

/-- The Zariski closure of a group `G` of invertible matrices over an infinite field: the smallest
Zariski closed subgroup of `GL n K` that contains `G`.  Its elements form the closure of the set `G`
in the Zariski topology.

See more: standard notion (Goren, Algebraic groups: Part II, Proposition 6.0.10) -/
def zariskiClosure (G : Subgroup (GL n K)) : Subgroup (GL n K) :=
  sInf {H | IsClosed[_root_.LinearAlgebraicGroup.zariskiTopology n K] (H : Set (GL n K)) ∧ G ≤ H}

end Published3.LinearAlgebraicGroup
