import Canon.Published.RootSystem.EulerForm
import Canon.RootSystem.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# The Euler conditions on c-vectors

In a cluster algebra with an acyclic exchange matrix the c-vectors of every seed are real roots. The
Euler form of the root lattice tells which families of roots occur, and it gives the exchange matrix
of the seed.

## Main definition

* `Published.Cluster.IsCMatrixFrame A B C`: the columns of `C` satisfy these conditions, and `B` is
  the exchange matrix that they give.
-/

namespace Published.Cluster

open QuantumGroup RootSystem

/-- The conditions on the matrix `C` of the c-vectors of a seed and on its exchange matrix `B` that
characterise, up to the order of the columns, the seeds of a cluster algebra of acyclic type. The
type is a Cartan datum `A` with a linear order of its indices: the initial exchange matrix has the
entry `-a i j` at `(i, j)` for `i < j` and the entry `a i j` for `i > j`. Let `E` be the Euler form
of `A` and `c i` the column `i` of `C`, in the basis of the simple roots. Then

* the columns are linearly independent real roots;
* `E (c i) (c j) = 0` if `c i` is positive and `c j` is negative;
* `E (c i) (c j) ≤ 0` if `i ≠ j` and both columns are positive or both are negative;
* the directed graph with an arrow from `i` to `j` when `i ≠ j` and `E (c i) (c j) ≠ 0` has no
  cycle;
* `E (c i) (c i) * B i j = E (c i) (c j) - E (c j) (c i)`.

See more: Speyer and Thomas, Acyclic cluster algebras revisited
See more: Reading and Speyer, Combinatorial frameworks for cluster algebras -/
structure IsCMatrixFrame {I : Type*} [Fintype I] [LinearOrder I] (A : CartanDatum I)
    (B C : Matrix I I ℤ) : Prop where
  /-- The columns are real roots. -/
  mem_roots : ∀ j, C.col j ∈ A.roots
  /-- The columns are linearly independent. -/
  linearIndependent : LinearIndependent ℤ C.col
  /-- The Euler form vanishes on a positive column followed by a negative one. -/
  euler_eq_zero : ∀ i j, 0 ≤ C.col i → C.col j ≤ 0 → eulerForm A (C.col i) (C.col j) = 0
  /-- The Euler form is nonpositive on two different columns of the same sign. -/
  euler_nonpos : ∀ i j, i ≠ j → (0 ≤ C.col i ∧ 0 ≤ C.col j ∨ C.col i ≤ 0 ∧ C.col j ≤ 0) →
    eulerForm A (C.col i) (C.col j) ≤ 0
  /-- There is no cycle of columns on whose successive members the Euler form is not zero. -/
  acyclic : ∀ i, ¬ Relation.TransGen
    (fun j l => j ≠ l ∧ eulerForm A (C.col j) (C.col l) ≠ 0) i i
  /-- The exchange matrix pairs coroots with roots under the skew-symmetrised Euler form. -/
  exchange : ∀ i j, eulerForm A (C.col i) (C.col i) * B i j =
    eulerForm A (C.col i) (C.col j) - eulerForm A (C.col j) (C.col i)

end Published.Cluster
