/-
Dimension functions on pointed graphs.
-/
import Canon.PrincipalGraph.Pointed
import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Dimension functions

The vertices of the principal graph of a subfactor `N ⊆ M` are bimodules.  Their dimensions form a
positive function on the vertices, with the value `1` at the distinguished vertex, which is an
eigenvector of the adjacency matrix; the eigenvalue is the square root of the index `[M : N]`.

## Main definition

* `Published2.PrincipalGraph.IsDimensionFunction G δ dim`: the function `dim` has these properties
  for the pointed graph `G` and the eigenvalue `δ`.
-/

namespace Published2.PrincipalGraph

/-- The function `dim` on the vertices of the pointed graph `G` is a *dimension function* with
eigenvalue `δ`: it is positive, it has the value `1` at the distinguished vertex, and it is an
eigenvector of the adjacency matrix, that is, the values at the neighbours of a vertex `v`, each
taken as often as there are edges to it, add up to `δ` times the value at `v`.

See more: jones-morrison-snyder-index-5 p.8
See more: jones-morrison-snyder-index-5 p.34
Convention: the graph may be infinite, and a vertex may have infinitely many neighbours if the sum of the values converges; then several eigenvalues are possible, and `δ` is part of the data. -/
structure IsDimensionFunction {V : Type*} (G : PointedGraph V) (δ : ℝ) (dim : V → ℝ) : Prop where
  /-- The distinguished vertex has dimension one. -/
  base : dim G.base = 1
  /-- Dimensions are positive. -/
  pos : ∀ v, 0 < dim v
  /-- The dimensions form an eigenvector of the adjacency matrix. -/
  eigen : ∀ v, HasSum (fun w => (G.adj v w : ℝ) * dim w) (δ * dim v)

end Published2.PrincipalGraph
