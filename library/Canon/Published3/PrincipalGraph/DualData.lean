import Canon.PrincipalGraph.Pointed
import Mathlib.Algebra.Group.Nat.Even

/-!
# Graph pairs with dual data

The principal graph of a subfactor consists of two pointed graphs, and taking duals of bimodules is
an involution on their vertices.

## Main definition

* `Published3.GraphPair`: two pointed graphs with depths and duality.
-/

namespace Published3

universe u

/-- A **graph pair** with its dual data: two pointed graphs `Γ₊` and `Γ₋`, in which every vertex has
a depth, its distance from the base vertex, and every edge joins vertices of consecutive depths;
and an involution on the vertices of both graphs together, the duality, which keeps the depth,
takes a vertex of even depth to a vertex of the same graph and a vertex of odd depth to a vertex of
the other graph.

See more: amp-classification-subfactors-index p.7
See more: amp-classification-subfactors-index p.8
See more: amp-classification-subfactors-index p.21
Convention: the graphs may be infinite and have multiple edges; the further constraints that the enumeration puts on a principal graph pair are not part of the structure. -/
structure GraphPair (V : Bool → Type u) where
  /-- The graph `Γ₊`, for `true`, and the graph `Γ₋`, for `false`. -/
  graph : (s : Bool) → PointedGraph (V s)
  /-- The depth of a vertex. -/
  depth : (s : Bool) → V s → ℕ
  /-- The dual of a vertex. -/
  dual : (Σ s, V s) → Σ s, V s
  /-- The base vertex is the only vertex of depth zero. -/
  depth_eq_zero : ∀ s v, depth s v = 0 ↔ v = (graph s).base
  /-- An edge joins vertices of consecutive depths. -/
  depth_adj : ∀ s v w, (graph s).adj v w ≠ 0 → depth s v = depth s w + 1 ∨ depth s w = depth s v + 1
  /-- A vertex that is not the base vertex has a neighbour of smaller depth. -/
  exists_lower : ∀ s v, depth s v ≠ 0 → ∃ w, (graph s).adj v w ≠ 0 ∧ depth s v = depth s w + 1
  /-- The dual of the dual of a vertex is the vertex. -/
  dual_dual : ∀ x, dual (dual x) = x
  /-- The dual of a vertex has the same depth. -/
  depth_dual : ∀ x, depth (dual x).1 (dual x).2 = depth x.1 x.2
  /-- The dual of a vertex lies on the same graph if the depth is even, else on the other one. -/
  dual_fst : ∀ x, (dual x).1 = x.1 ↔ Even (depth x.1 x.2)

end Published3
