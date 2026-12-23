/-
The big cell of the general linear group.
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The big cell `B₊ B₋` of `GL_N`

With the diagonal torus and the upper triangular Borel subgroup, the big cell of `GL_N` is the
open set of the products of an invertible upper triangular matrix and an invertible lower
triangular one.

## Main definitions

* `QuantumGroup.bigCell R N`: the big cell, as a set of matrices.
-/

namespace QuantumGroup

/-- The **big cell** `G° = B₊ B₋` of `GL_N`, for the Borel subgroup `B₊` of upper triangular
matrices and the opposite one `B₋` of lower triangular matrices: the matrices `U * L` with `U`
upper and `L` lower triangular, both invertible.  Over a field these are the matrices all of whose
lower right corner minors are nonzero.

See more: ganev-jordan-safronov p.12
Convention: `B₊` is upper triangular, as for `ReductiveDatum.gl`, and the order is `B₊ B₋`; for this R-matrix the lower right corner generators of the reflection equation algebra are then the `q`-central ones; any commutative ring is allowed. -/
def bigCell (R : Type*) [CommRing R] (N : ℕ) : Set (Matrix (Fin N) (Fin N) R) :=
  {M | ∃ U L : Matrix (Fin N) (Fin N) R, U.BlockTriangular id ∧
    L.BlockTriangular OrderDual.toDual ∧ IsUnit U.det ∧ IsUnit L.det ∧ M = U * L}

end QuantumGroup
