import Canon.PrincipalGraph.Pointed
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Data.Finsupp.Defs

/-!
# The norm of a graph

The norm of a graph is the operator norm of its adjacency matrix on the square summable
functions on the vertices. The graph may have infinitely many vertices and a vertex may have
infinitely many neighbours, so the value is taken in `[0, ∞]` and is computed on vectors with
finite support only.

## Main definition

* `PointedGraph.graphNorm`: the norm of a graph, as an extended nonnegative real number.
-/

open scoped ENNReal

namespace PointedGraph

variable {V : Type*}

/-- The norm of the graph `G`: the least upper bound, over all real vectors `x` with finite
support and `∑ v, x v ^ 2 ≤ 1`, of the `ℓ²` length of `A x`, where `A = G.adj` is the adjacency
matrix and `(A x) w = ∑ v, A w v * x v`. The square sum of `A x` is an unordered sum of
extended nonnegative reals, so the value is `∞` exactly when the adjacency matrix is unbounded
on finitely supported vectors. The base vertex plays no role.

See more: jones-morrison-snyder-index-5 p.8
Convention: the value is `∞` when the adjacency matrix is unbounded, a default outside the source's domain, where it has no operator norm; vectors are real (the matrix is real, so complex vectors give the same supremum). -/
noncomputable def graphNorm (G : PointedGraph V) : ℝ≥0∞ :=
  ⨆ x : {x : V →₀ ℝ // ∑ v ∈ x.support, x v ^ 2 ≤ 1},
    (∑' w, ENNReal.ofReal ((∑ v ∈ x.1.support, (G.adj w v : ℝ) * x.1 v) ^ 2)) ^ (1 / 2 : ℝ)

end PointedGraph
