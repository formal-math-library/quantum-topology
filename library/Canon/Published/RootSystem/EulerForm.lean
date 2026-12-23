/-
The Euler form of a Cartan datum with ordered simple roots.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# The Euler form of a Cartan datum

Let `(a i j)` be a symmetrizable generalized Cartan matrix with symmetrizers `d i`, and let its
index set be linearly ordered.  The order orients the Dynkin diagram without cycles: each edge
points from its larger to its smaller end.  This gives a quiver or, when the symmetrizers are not
all `1`, a species.  Its Euler form is the bilinear form on the root lattice that sends the classes
of two representations `V` and `W` to `dim Hom (V, W) - dim Ext¹ (V, W)`.

## Main definitions

* `Published.RootSystem.eulerMatrix`: the matrix of the Euler form on the simple roots.
* `Published.RootSystem.eulerForm`: the Euler form on the root lattice.
-/

namespace Published.RootSystem

variable {I : Type*} [LinearOrder I] (C : QuantumGroup.CartanDatum I)

/-- The *Euler matrix* of a Cartan datum with a linearly ordered index set: the lower triangular
half of the symmetric matrix `d i * a i j`.  Its entry at `(i, j)` is the symmetrizer `d i` for
`i = j`, the entry `d i * a i j` of that matrix for `j < i`, and `0` for `i < j`.

See more: standard textbooks
Convention: the edges of the Dynkin diagram are oriented from the larger to the smaller end, so that `- d i * a i j` is the dimension of `Ext¹ (S i, S j)` for `j < i`; the opposite order gives the transposed matrix. -/
def eulerMatrix : Matrix I I ℤ :=
  Matrix.of fun i j => if i = j then (C.d i : ℤ) else if j < i then C.pairing i j else 0

/-- The *Euler form*, or *Ringel form*, of a Cartan datum with a linearly ordered index set: the
bilinear form on the root lattice `ℤ ^ I` whose matrix on the simple roots is the Euler matrix.
It is not symmetric; its symmetrization is the invariant form `(α_i, α_j) = d i * a i j`.

See more: standard textbooks -/
def eulerForm [Fintype I] : LinearMap.BilinForm ℤ (I → ℤ) :=
  Matrix.toBilin' (eulerMatrix C)

end Published.RootSystem
