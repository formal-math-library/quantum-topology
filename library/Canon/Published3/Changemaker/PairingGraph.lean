import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# The pairing graph of a basis of a lattice

A basis of an integral lattice, or any family of its vectors, gives a graph in which the vectors
that are not orthogonal are joined. A sublattice that is spanned by the vectors of a component of
this graph is orthogonal to those of the other components.

## Main definitions

* `Published3.pairingGraph B v`: the pairing graph of the vectors `v i` for the pairing `B`.
-/

namespace Published3

/-- The **pairing graph** of a basis of a lattice, or of any family `v` of vectors in it: there is
one vertex for each vector, and two different vertices are joined by an edge when the pairing `B` of
their vectors is not zero.

See more: greene-lens-space-realization p.12
Convention: the vertices are the indices of the vectors; for the lattice of integer vectors with their scalar product `B` is `dotProductBilin ℤ ℤ`. -/
def pairingGraph {ι L : Type*} [AddCommGroup L] (B : LinearMap.BilinForm ℤ L) (v : ι → L) :
    SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => B (v i) (v j) ≠ 0

end Published3
