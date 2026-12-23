import Canon.Published5.PathMatrix
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Pointed graphs and their paths

## Main definitions

* `Published5.PointedGraph`: a finite connected bipartite graph with a base vertex and its
  Perron–Frobenius weights.
* `Published5.PointedGraph.Path`: the paths from the base vertex.
* `Published5.PointedGraph.stringTrace`: the trace of a matrix between paths.
-/

noncomputable section

namespace Published5

/-- A finite connected bipartite graph with at least one edge and with a base vertex `∗`, together
with its Perron–Frobenius eigenvalue and eigenvector. Several edges may join the same vertices.

See more: asaeda-haagerup-exotic-subfactors p.14
See more: asaeda-haagerup-exotic-subfactors p.16
Convention: the eigenvector has the value 1 at the base vertex; the graph determines it and the eigenvalue, so they are no further choice. -/
structure PointedGraph where
  /-- The vertices. -/
  Vertex : Type
  [fintypeVertex : Fintype Vertex]
  [decidableEqVertex : DecidableEq Vertex]
  /-- The edges between two vertices, read from the first to the second. -/
  Edge : Vertex → Vertex → Type
  [fintypeEdge : ∀ u v, Fintype (Edge u v)]
  [decidableEqEdge : ∀ u v, DecidableEq (Edge u v)]
  /-- An edge read backwards. -/
  rev : ∀ {u v}, Edge u v → Edge v u
  rev_rev : ∀ {u v} (e : Edge u v), rev (rev e) = e
  /-- The base vertex `∗`. -/
  base : Vertex
  /-- The side of a vertex in the bipartition: `false` for the side of the base vertex. -/
  odd : Vertex → Bool
  odd_base : odd base = false
  odd_of_edge : ∀ {u v}, Edge u v → odd v = !odd u
  connected : ∀ v, Relation.ReflTransGen (fun u v => Nonempty (Edge u v)) base v
  /-- The Perron–Frobenius eigenvector. -/
  weight : Vertex → ℝ
  weight_pos : ∀ v, 0 < weight v
  weight_base : weight base = 1
  /-- The Perron–Frobenius eigenvalue, which is the norm of the graph. -/
  norm : ℝ
  norm_pos : 0 < norm
  sum_weight : ∀ u, ∑ v, Fintype.card (Edge u v) * weight v = norm * weight u

namespace PointedGraph

variable (K : PointedGraph)

instance : Fintype K.Vertex := K.fintypeVertex

instance : DecidableEq K.Vertex := K.decidableEqVertex

instance (u v : K.Vertex) : Fintype (K.Edge u v) := K.fintypeEdge u v

instance (u v : K.Vertex) : DecidableEq (K.Edge u v) := K.decidableEqEdge u v

/-- The paths of length `n` from the base vertex to a vertex: a path of length `n + 1` is a path of
length `n` followed by an edge. -/
def Path : ℕ → K.Vertex → Type
  | 0, v => PLift (K.base = v)
  | n + 1, v => Prolong (Path n) K.Edge v

instance fintypePath : ∀ (n : ℕ) (v : K.Vertex), Fintype (K.Path n v)
  | 0, v => (inferInstance : Fintype (PLift (K.base = v)))
  | n + 1, v => letI := fintypePath n; (inferInstance : Fintype (Prolong (K.Path n) K.Edge v))

instance decidableEqPath : ∀ (n : ℕ) (v : K.Vertex), DecidableEq (K.Path n v)
  | 0, v => (inferInstance : DecidableEq (PLift (K.base = v)))
  | n + 1, v =>
    letI := decidableEqPath n
    (inferInstance : DecidableEq (Prolong (K.Path n) K.Edge v))

variable {K}

/-- The trace of the matrices between paths of length `n`: a path from `∗` to `v` counts with the
weight of `v`, divided by the `n`-th power of the norm of the graph. -/
def stringTrace {P : K.Vertex → Type} [∀ v, Fintype (P v)] (n : ℕ) :
    (∀ v, Matrix (P v) (P v) ℂ) →ₗ[ℂ] ℂ :=
  ((K.norm : ℂ)⁻¹ ^ n) • ∑ v, (K.weight v : ℂ) • Matrix.traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.proj v

end PointedGraph

end Published5
