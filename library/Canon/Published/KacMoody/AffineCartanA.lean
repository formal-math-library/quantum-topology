/-
The affine Cartan matrix of type A.
-/
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The affine Cartan matrix of type A

The Dynkin diagram of the affine Lie algebra of `sl n` is a cycle of `n` vertices. It has the type
`A_{n-1}^{(1)}`, and a cycle of two vertices is a double edge.

## Main definitions

* `Published.KacMoody.affineCartanA n`: the Cartan matrix of the cycle of `n` vertices.
-/

namespace Published.KacMoody

/-- The *affine Cartan matrix of type `A_{n-1}^{(1)}`*, for `2 ≤ n`: the generalized Cartan matrix of
the cycle whose vertices are the residues modulo `n`. The entries on the diagonal are `2`, and the
entry at two different vertices is minus the number of edges between them.

See more: fomin-zelevinsky-cluster-algebras-ii p.38; kolb-quantum-symmetric-kac p.14
Convention: the vertices are numbered along the cycle by `ℤ / n`; outside the range of the sources, `n = 1` gives the zero matrix, that of a loop, and `n = 0` the matrix of the infinite line `ℤ`. -/
def affineCartanA (n : ℕ) : Matrix (ZMod n) (ZMod n) ℤ :=
  Matrix.of fun i j =>
    (if i = j then 2 else 0) - (if j = i + 1 then 1 else 0) - (if i = j + 1 then 1 else 0)

end Published.KacMoody
