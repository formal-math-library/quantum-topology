/-
Unions of diagonal subspaces of a power of a space.
-/
import Mathlib.Data.Set.Lattice
import Mathlib.Data.Setoid.Basic

/-!
# Diagonal arrangements

A diagonal subspace of the power `X ^ I` is given by equalities between coordinates.  The pairs of
coordinates that it makes equal form an equivalence relation on `I`, and every equivalence relation
gives a diagonal subspace.  A family of diagonal subspaces is a diagonal arrangement.

## Main definitions

* `Published3.diagonalSubspace X r`: the diagonal subspace of the equivalence relation `r`.
* `Published3.diagonalUnion X A`: the union of the diagonal subspaces of the relations in `A`.
-/

namespace Published3

variable {I : Type*} (X : Type*)

/-- The **diagonal subspace** of the power `X ^ I` at the equivalence relation `r` on the index set
`I`: the families `x` with `x i = x j` for all related `i` and `j`.

See more: standard notion (A. Björner and V. Welker, The homology of k-equal manifolds and related partition lattices, Section 1) -/
def diagonalSubspace (r : Setoid I) : Set (I → X) :=
  {x | ∀ i j, r i j → x i = x j}

/-- The **union of a diagonal arrangement** in the power `X ^ I`: the families that lie on the
diagonal subspace of one of the equivalence relations in the set `A`.

See more: standard notion (A. Björner and V. Welker, The homology of k-equal manifolds and related partition lattices, Section 1)
Convention: an arrangement is given by the set `A` of the equivalence relations of its diagonal subspaces, which may be infinite. -/
def diagonalUnion (A : Set (Setoid I)) : Set (I → X) :=
  ⋃ r ∈ A, diagonalSubspace X r

end Published3
