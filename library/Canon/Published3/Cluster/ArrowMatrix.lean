/-
The skew-symmetric matrix of a directed graph.
-/
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The matrix of a directed graph

A directed graph with multiple edges, or quiver, on the vertex set `V` is given up to the names of
its edges by the numbers `a i j` of edges from `i` to `j`.  The edges of a quiver without loops and
oriented 2-cycles are recorded by a skew-symmetric matrix.

## Main definition

* `Published3.arrowMatrix a`: the skew-symmetric matrix `B(Γ)` of the directed graph `Γ` with
  `a i j` edges from `i` to `j`.
-/

namespace Published3

/-- The skew-symmetric matrix `B(Γ)` of the directed graph `Γ` with vertex set `V` and `a i j` edges
from `i` to `j`: the entry in the row of `i` and the column of `j` is the number of edges that go
from `i` to `j`, less the number of those that go from `j` to `i`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.20
Convention: the graph is given by its numbers of edges; loops and pairs of opposite edges, which the source excludes, are admitted and contribute nothing. -/
def arrowMatrix {V : Type*} (a : V → V → ℕ) : Matrix V V ℤ :=
  Matrix.of fun i j => (a i j : ℤ) - a j i

end Published3
