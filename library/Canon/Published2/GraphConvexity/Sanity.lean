/-
Tests for locally convex sets of vertices.
-/
import Canon.Published2.GraphConvexity
import Mathlib.Combinatorics.SimpleGraph.Circulant

/-!
# Tests for local convexity

The form without distances; convex sets, cliques and intersections; paths in cycles, among them a
locally convex path that is not convex.
-/

namespace Published2.GraphConvexitySanity

open GraphConvexity

variable {V : Type*} {G : SimpleGraph V} {S T : Set V}

/-- Property. Two vertices are at distance two when they are different, not adjacent, and have a
common neighbour. -/
theorem isLocallyConvex_iff : IsLocallyConvex G S ↔
    ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v → ∀ w, G.Adj u w → G.Adj v w → w ∈ S := by
  refine forall₄_congr fun u _ v _ => ?_
  rw [SimpleGraph.edist_eq_two_iff]
  exact ⟨fun h h1 h2 w hu hv => h ⟨h1, h2, w, hu, hv⟩ ⟨hu, hv⟩, fun h h1 w hw =>
    h h1.1 h1.2.1 w hw.1 hw.2⟩

/-- Property. A convex set, which contains every vertex on a shortest path between two of its
members, is locally convex. -/
theorem isLocallyConvex_of_convex
    (h : ∀ u ∈ S, ∀ v ∈ S, G.edist u v ≠ ⊤ → ∀ w, G.edist u w + G.edist w v = G.edist u v → w ∈ S) :
    IsLocallyConvex G S := by
  intro u hu v hv h2 w hw
  refine h u hu v hv (by simp [h2]) w ?_
  rw [h2, SimpleGraph.edist_eq_one_iff_adj.2 hw.1, SimpleGraph.edist_eq_one_iff_adj.2 hw.2.symm]
  rfl

/-- Property. The intersection of two locally convex sets is locally convex. -/
theorem IsLocallyConvex.inter (hS : IsLocallyConvex G S) (hT : IsLocallyConvex G T) :
    IsLocallyConvex G (S ∩ T) :=
  fun u hu v hv h _ hw => ⟨hS u hu.1 v hv.1 h hw, hT u hu.2 v hv.2 h hw⟩

/-- Example. A clique is locally convex. -/
theorem isLocallyConvex_of_isClique (h : G.IsClique S) : IsLocallyConvex G S :=
  isLocallyConvex_iff.2 fun _ hu _ hv h1 h2 => absurd (h hu hv h1) h2

/-- Example. Half of a hexagon is locally convex.  It is not convex, since there is a second
shortest path between its ends. -/
theorem hexagon : IsLocallyConvex (SimpleGraph.cycleGraph 6) {0, 1, 2, 3} := by
  rw [isLocallyConvex_iff]
  decide

/-- Non-example. Two vertices of a hexagon at distance two are not locally convex. -/
theorem hexagon_not : ¬ IsLocallyConvex (SimpleGraph.cycleGraph 6) {0, 2} := by
  rw [isLocallyConvex_iff]
  decide

/-- Non-example. A path of two edges in a square is not locally convex, because its ends have a
second common neighbour. -/
theorem square : ¬ IsLocallyConvex (SimpleGraph.cycleGraph 4) {0, 1, 2} := by
  rw [isLocallyConvex_iff]
  decide

end Published2.GraphConvexitySanity
