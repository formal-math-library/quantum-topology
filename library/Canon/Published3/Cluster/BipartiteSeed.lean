import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Bipartite seeds of cluster algebras

A seed is bipartite when every vertex of its quiver is a source or a sink.  Hernandez and Leclerc
study the cluster algebra of such a seed in which every exchangeable variable has one frozen
variable of its own.

## Main definitions

* `Published3.Cluster.IsBipartite`: an exchange matrix is bipartite for a sign function.
* `Published3.Cluster.yHat`: the monomials `ŷ_j` of a seed.
* `Published3.Cluster.adjacentVariable`: the new variable in a neighbouring seed of the bipartite
  seed of Hernandez and Leclerc.
-/

namespace Published3.Cluster

/-- The exchange matrix `B` is **bipartite** with the **sign function** `ε`: when `b_ij > 0` then
`ε i = 1` and `ε j = -1`.  When `B` is skew-symmetric, the matrix of a quiver, this says that every
arrow joins a vertex of sign `-1` and a vertex of sign `1` and that all arrows lead the same way, so
that every vertex is a source or a sink.

See more: fomin-zelevinsky-cluster-algebras-ii p.6
See more: hernandez-leclerc-cluster-algebras-quantum p.27
Convention: the sign function is an argument, and its values at vertices without arrows are free; for a set of exchangeable labels take the square submatrix of the exchange matrix on it. -/
def IsBipartite {I : Type*} (B : Matrix I I ℤ) (ε : I → ℤˣ) : Prop :=
  ∀ i j, 0 < B i j → ε i = 1 ∧ ε j = -1

variable {F : Type*} [Field F]

/-- The monomial `ŷ_j = ∏ x_i ^ b_ij` of the seed with the extended cluster `x` and the exchange
matrix `B`, for an exchangeable label `j`.  The product is over all labels `i`; its part over the
frozen ones is the coefficient `y_j`.

See more: nakajima-quiver-varieties-cluster p.14
See more: hernandez-leclerc-cluster-algebras-quantum p.27
Convention: rows of `B` are labelled by all variables and columns by the exchangeable ones; for any family in a field and any integer matrix. -/
def yHat {m n : Type*} [Fintype m] (x : m → F) (B : Matrix m n ℤ) (j : n) : F :=
  ∏ i, x i ^ B i j

/-- The cluster variable `x'_i = (f_i + ∏_{j ≠ i} x_j ^ (-a_ij)) / x_i` that replaces `x_i` in the
neighbouring seed in the direction `i`, for the bipartite seed of Hernandez and Leclerc with the
Cartan matrix `A`: its exchangeable variables are the `x_i`, and `f_i` is the frozen variable that
belongs to `x_i`.  The product is over the neighbours `j` of `i` in the Dynkin diagram.

See more: hernandez-leclerc-cluster-algebras-quantum p.13
See more: nakajima-quiver-varieties-cluster p.38
Convention: for any square integer matrix `A` and any families `x` and `f` in a field; the source has the Cartan matrix of a simply laced diagram. -/
def adjacentVariable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℤ) (x f : I → F)
    (i : I) : F :=
  (f i + ∏ j ∈ Finset.univ.erase i, x j ^ (-A i j)) / x i

end Published3.Cluster
