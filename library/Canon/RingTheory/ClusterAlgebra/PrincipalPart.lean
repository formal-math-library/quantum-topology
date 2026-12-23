/-
The principal part of an exchange matrix.
-/
import Mathlib.Data.Finset.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The principal part of an exchange matrix

The exchange matrix of a seed of a cluster algebra of geometric type is an integer matrix whose
rows are labelled by all the indices of the seed and whose columns are labelled by the
exchangeable ones.  Its principal part is the square matrix made of the rows with exchangeable
labels.

## Main definitions

* `Matrix.principalPart`: the principal part of an integer matrix whose column labels are some
  of its row labels.
-/

namespace Matrix

/-- The principal part of an integer matrix `B` whose rows are labelled by `ι` and whose columns
are labelled by the members of a finite subset `ex` of `ι`: the square matrix with rows and
columns labelled by `ex` that is made of the rows of `B` with a label in `ex`.  For the `m × n`
exchange matrix of a seed, with rows labelled by `[1, m]` and columns by the `n` exchangeable
indices, it is the `n × n` matrix that the definition of a seed asks to be skew-symmetrizable.

See more: berenstein-zelevinsky-quantum-cluster p.4
See more: berenstein-zelevinsky-quantum-cluster p.3 -/
def principalPart {ι : Type*} {ex : Finset ι} (B : Matrix ι ex ℤ) : Matrix ex ex ℤ :=
  of fun i j => B i j

end Matrix
