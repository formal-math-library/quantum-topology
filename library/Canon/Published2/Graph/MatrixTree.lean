import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Logic.Relation

/-!
# Incidence matrix, Laplacian matrices and rooted trees of a directed multigraph

A directed multigraph with the vertices `V` and the edges `E` is given by two functions
`s t : E → V`: the edge `e` goes from its initial point `s e` to its terminal point `t e`.  Loops
and parallel edges are allowed.  This file defines the matrices and the trees of the matrix-tree
theorem.

## Main definitions

* `Published2.DirectedMultigraph.incidence R s t`: the incidence matrix, with entries in `R`.
* `Published2.DirectedMultigraph.laplacian s t w`: the Laplacian matrix of the multigraph without
  its directions, for weights `w` on the edges.
* `Published2.DirectedMultigraph.directedLaplacian s t w`: the Laplacian matrix of the directed
  multigraph, for weights `w` on the edges.
* `Published2.DirectedMultigraph.IsRootedTree s t r T`: the set `T` of edges is a spanning tree
  directed away from the root `r`.
-/

namespace Published2.DirectedMultigraph

variable {V E R : Type*} [DecidableEq V]

variable (R) in
/-- The **incidence matrix** of a directed multigraph.  Its entry at the vertex `v` and the edge `e`
is `1` if `e` starts at `v`, `-1` if `e` ends at `v`, and `0` otherwise.  The entries of a loop are
all `0`.

Original citation: Biggs, Algebraic graph theory.
See more: standard notion (Ghosh, Meyer, Digraph arborescences and matrix determinants, arXiv:2309.05827,
Definition 2)
Convention: an edge has the sign `1` at its initial point and `-1` at its terminal point. -/
def incidence [CommRing R] (s t : E → V) : Matrix V E R :=
  .of fun v e => (if s e = v then 1 else 0) - (if t e = v then 1 else 0)

/-- The **Laplacian matrix** `L` of a finite multigraph with weights on its edges, by means of an
orientation: `L = D W Dᵗ`, where `D` is the incidence matrix and `W` the diagonal matrix of the
weights.  For weights `1` the entry at two distinct vertices is minus the number of edges between
them, and the diagonal entry at a vertex is its degree.

See more: ellis-monaghan-merino-tutte p.9
See more: ellis-monaghan-merino-tutte p.10
Convention: loops count for nothing. -/
def laplacian [Fintype E] [CommRing R] (s t : E → V) (w : E → R) : Matrix V V R :=
  .of fun i j => ∑ e, incidence R s t i e * w e * incidence R s t j e

/-- The **Laplacian matrix** of a finite directed multigraph with weights on its edges.  Its entry
at two distinct vertices `i` and `j` is minus the weight of the edges from `i` to `j`, and its
diagonal entry at `j` is the weight of the edges from the other vertices to `j`.

See more: boden-karimi-classical-results-alternating p.12 -/
def directedLaplacian [Fintype E] [CommRing R] (s t : E → V) (w : E → R) : Matrix V V R :=
  .of fun i j => if i = j then ∑ e with s e ≠ j ∧ t e = j, w e else -∑ e with s e = i ∧ t e = j, w e

omit [DecidableEq V] in
/-- The set `T` of edges of a directed multigraph with `n` vertices is a **rooted tree** with the
root `r`: it has `n - 1` edges, and every vertex is the terminal point of a path of edges in `T`
with the initial point `r`.

See more: boden-karimi-classical-results-alternating p.12 -/
def IsRootedTree [Fintype V] (s t : E → V) (r : V) (T : Finset E) : Prop :=
  T.card + 1 = Fintype.card V ∧
    ∀ v, Relation.ReflTransGen (fun a b => ∃ e ∈ T, s e = a ∧ t e = b) r v

end Published2.DirectedMultigraph
