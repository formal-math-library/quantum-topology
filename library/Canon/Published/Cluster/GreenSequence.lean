/-
Green sequences of mutations of an exchange matrix.
-/
import Canon.Cluster.ExchangeMatrix
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Green mutation sequences

The *framed* matrix of an exchange matrix `B` has the rows of `B` and below them those of the
identity matrix. It is the exchange matrix of the framed quiver, in which every vertex has one
arrow to a frozen copy of itself. After any mutations the column of a vertex below the principal
part is its c-vector. Keller colours the vertex green when no frozen vertex has an arrow to it,
that is when its c-vector has no negative entry, and studies the sequences of mutations at green
vertices.

* `Published.Cluster.IsGreenSequence B ks`: all the mutations of the list `ks` take place at green
  vertices.
-/

namespace Published.Cluster

open _root_.Cluster (matrixMutation)

variable {n : Type*} [DecidableEq n]

/-- The list `ks = [k₁, …, k_N]` is a **green mutation sequence** for the exchange matrix `B`:
for every `t`, the vertex `k_t` is green once the framed matrix, with the rows of `B` above those
of the identity, has been mutated at `k₁, …, k_{t-1}`. Green means that all the entries of the
column of `k_t` in the lower half, its c-vector, are nonnegative.

See more: Brüstle, Dupont and Pérotin, On maximal green sequences, Definition 1.8
Convention: `B i j` counts the arrows from `j` to `i`, less those from `i` to `j`, so that each vertex of the framed quiver has an arrow to its frozen copy; every square integer matrix is allowed. -/
def IsGreenSequence (B : Matrix n n ℤ) (ks : List n) : Prop :=
  ∀ (t : Fin ks.length) (i : n),
    0 ≤ (ks.take t).foldl (matrixMutation Sum.inl) (Matrix.fromRows B 1) (.inr i) (ks.get t)

end Published.Cluster
