import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Pointed multigraphs and the graph norm

Principal graphs of subfactors are undirected multigraphs with a marked vertex. This file
defines such graphs, their isomorphisms, and the operator norm of the adjacency matrix.
-/

noncomputable section

open scoped ENNReal

namespace Canon.Subfactor

universe u v

/-- An undirected multigraph with a marked point: a type of vertices, a symmetric edge
multiplicity, and a vertex. The principal graphs of subfactors are graphs of this kind. Loops are
allowed, and no local finiteness or connectedness is imposed.


-/
structure PointedGraph : Type (u + 1) where
  /-- The vertices. -/
  V : Type u
  /-- The number of edges between two vertices. -/
  mult : V → V → ℕ
  mult_comm : ∀ x y, mult x y = mult y x
  /-- The distinguished vertex. -/
  base : V

namespace PointedGraph

/-- Two pointed multigraphs are isomorphic if a bijection of their vertices carries the base
point to the base point and preserves the number of edges between any two vertices.

-/
def IsIsomorphic (G : PointedGraph.{u}) (H : PointedGraph.{v}) : Prop :=
  ∃ e : G.V ≃ H.V, (∀ x y, H.mult (e x) (e y) = G.mult x y) ∧ e G.base = H.base

/-- The pointed graph on `Fin n` with the given list of edges, each listed once. The adjacency
counts both ends, so a listed loop adds two at its vertex. -/
abbrev ofEdges {n : ℕ} (edges : List (Fin n × Fin n)) (base : Fin n) : PointedGraph where
  V := Fin n
  mult x y := edges.count (x, y) + edges.count (y, x)
  mult_comm _ _ := add_comm _ _
  base := base

/-- The image of a finitely supported vector under the adjacency matrix. -/
def adjApply (G : PointedGraph.{u}) (f : G.V →₀ ℝ) (x : G.V) : ℝ :=
  f.sum fun y c => (G.mult x y : ℝ) * c

/-- The norm `‖G‖ ∈ [0, ∞]` of a graph: the operator norm on `ℓ²` of the vertices of its
adjacency matrix, computed as the supremum of `‖A f‖₂` over finitely supported real vectors
`f` with `‖f‖₂ ≤ 1`. It is `∞` if the adjacency matrix does not define a bounded operator.



-/
def graphNorm (G : PointedGraph.{u}) : ℝ≥0∞ :=
  ⨆ (f : G.V →₀ ℝ) (_ : f.sum (fun _ c => c ^ 2) ≤ 1),
    (∑' x, ENNReal.ofReal (G.adjApply f x ^ 2)) ^ (1 / 2 : ℝ)

end PointedGraph

end Canon.Subfactor

end
