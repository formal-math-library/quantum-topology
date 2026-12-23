/-
The weighted Laplacian of a directed graph.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The weighted Laplacian of a directed graph

A finite directed graph whose edges carry weights is given by the matrix of the total weights of
the edges from one vertex to another.  Its Laplacian has these weights, with a minus sign, off the
diagonal, and on it the total weights that enter the vertices.  The matrix-tree theorem says that
its principal minors add up the weights of the rooted trees.

## Main definitions

* `Published3.weightedLaplacian`: the weighted Laplacian.
-/

namespace Published3

variable {V R : Type*} [Fintype V] [DecidableEq V] [AddCommGroup R]

/-- The graph matrix, or weighted Laplacian, of a finite directed graph in which the edges from
the vertex `i` to the vertex `j` have the total weight `a i j`: its entry in the row `i` and the
column `j` is `-a i j` for different vertices, and on the diagonal stands the total weight of the
edges that end at `i` and start elsewhere.

See more: boden-karimi-classical-results-alternating p.12
Convention: the source counts edges, that is, all of them have the weight `1`; here weights in any abelian group are allowed. The graphs of the source have no loops; the entries `a i i` do not matter. -/
def weightedLaplacian (a : Matrix V V R) : Matrix V V R :=
  Matrix.of fun i j => if i = j then ∑ k ∈ Finset.univ.erase i, a k i else -a i j

end Published3
