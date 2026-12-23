/-
Stability of a principal graph at a depth.
-/
import Mathlib.Logic.Basic
import Mathlib.Data.Nat.Basic

/-!
# Stability of a graph at a depth

## Main definitions

* `SmallIndexSubfactors.IsStableAtDepth`: a graph with a depth on its vertices neither merges,
  splits nor has a multiple edge between two consecutive depths.
-/

namespace SmallIndexSubfactors

/-- A graph, given by its numbers of edges `adj` and the depths of its vertices, is stable at
depth `k` if between the depths `k` and `k + 1` it does not split (two edges with the same lower
end have the same upper end), does not merge (two edges with the same upper end have the same
lower end) and has no multiple edge.

See more: amp-classification-subfactors-index p.12
See more: jones-morrison-snyder-index-5 p.32
Convention: any numbers of edges and any depth function are allowed; a vertex of depth `k + 1` is not required to have a neighbour of depth `k`, which it has in a principal graph, where exactly one and at most one then agree. -/
def IsStableAtDepth {V : Type*} (adj : V → V → ℕ) (depth : V → ℕ) (k : ℕ) : Prop :=
  ∀ v v' w w' : V, depth v = k → depth v' = k → depth w = k + 1 → depth w' = k + 1 →
    adj v w ≠ 0 → adj v' w' ≠ 0 → (v = v' ↔ w = w') ∧ adj v w = 1

end SmallIndexSubfactors
