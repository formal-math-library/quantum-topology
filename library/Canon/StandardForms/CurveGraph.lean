/-
Stable translation lengths of graph automorphisms.
-/
import Mathlib.Algebra.Order.Group.End
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Stable translation length

The stable (or asymptotic) translation length of an automorphism of a connected graph, as it is
used for mapping classes acting on the curve graph.

## Main definitions

* `StandardForms.CurveGraph.IsStableTranslationLength G e τ`: the number `τ` is the stable
  translation length of the automorphism `e` of `G`.
-/

open Filter
open scoped Topology

namespace StandardForms.CurveGraph

/-- The real number `τ` is the *stable translation length* of the automorphism `e` of the
connected graph `G`: for every vertex `v` it is the limit of `d (v, e ^ n v) / n` as `n` tends to
infinity, `d` being the edge-path distance.

See more: standard textbooks
Convention: only for connected graphs (false otherwise, where the distance has no meaning); the limit is along positive powers and is asked at every vertex, though one vertex suffices. -/
def IsStableTranslationLength {V : Type*} (G : SimpleGraph V) (e : G ≃g G) (τ : ℝ) : Prop :=
  G.Connected ∧ ∀ v : V, Tendsto (fun n : ℕ => (G.dist v ((e ^ n) v) : ℝ) / n) atTop (𝓝 τ)

end StandardForms.CurveGraph
