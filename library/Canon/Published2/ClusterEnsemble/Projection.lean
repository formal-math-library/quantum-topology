/-
The projection of a cluster ensemble in the coordinates of a seed.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The projection of a cluster ensemble

A cluster ensemble consists of an `A`-space and an `X`-space, and a map `p` from the one to the
other. A seed gives coordinates on both, and there `p` is a monomial map with the exchange matrix as
exponents.

## Main definition

* `Published2.ClusterEnsemble.projection ε A`: the `X`-coordinates of the image of a point.
-/

namespace Published2

namespace ClusterEnsemble

/-- The *projection* `p` of a cluster ensemble in the coordinates of a seed with the exchange matrix
`ε`: it sends the point with the `A`-coordinates `A j` to the point with the `X`-coordinates
`∏ j, A j ^ ε i j`.

The coordinates are units of a ring, non-zero elements of a field, or more generally elements of a
commutative group. For tropical points the group is that of the integers, written additively, and
`p` is the linear map with the matrix `ε`.

See more: fock-goncharov-cluster-ensembles p.8
See more: fock-goncharov-moduli-local-systems p.134
See more: fock-goncharov-moduli-local-systems p.176
Convention: the rows and the columns of `ε` may have different indices, as on p.134 of the second source, where only inner edges have `X`-coordinates. -/
def projection {I J G : Type*} [Fintype J] [DivisionCommMonoid G] (ε : Matrix I J ℤ) (A : J → G)
    (i : I) : G :=
  ∏ j, A j ^ ε i j

end ClusterEnsemble

end Published2
