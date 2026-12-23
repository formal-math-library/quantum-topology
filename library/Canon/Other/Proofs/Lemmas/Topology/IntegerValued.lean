import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Order.Real

/-!
# Continuous functions with integer values

A continuous real function with integer values on a set is locally constant there, and constant
where the set is preconnected.

## Main results

* `Canon.eq_of_isPreconnected_of_int`, `Canon.eventually_eq_of_int`
-/

open Set Filter Topology

namespace Canon

variable {α : Type*} [TopologicalSpace α] {S : Set α} {f : α → ℝ}

/-- A continuous function on a preconnected set with integer values is constant. -/
theorem eq_of_isPreconnected_of_int (hS : IsPreconnected S) (hc : ContinuousOn f S)
    (h : ∀ x ∈ S, ∃ n : ℤ, f x = n) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  refine hS.constant_of_mapsTo (T := range ((↑) : ℤ → ℝ)) ?_ hc
    (fun z hz => let ⟨n, hn⟩ := h z hz; ⟨n, hn.symm⟩) hx hy
  rw [isDiscrete_iff_discreteTopology]
  exact Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.discreteTopology

/-- A continuous function with integer values is near each point the value there. -/
theorem eventually_eq_of_int {x : α} (hc : ContinuousWithinAt f S x)
    (h : ∀ y ∈ S, ∃ n : ℤ, f y = n) (hx : x ∈ S) : ∀ᶠ y in 𝓝[S] x, f y = f x := by
  filter_upwards [hc.eventually (Metric.ball_mem_nhds (f x) one_pos), self_mem_nhdsWithin]
    with y hy hyS
  obtain ⟨m, hm⟩ := h y hyS
  obtain ⟨n, hn⟩ := h x hx
  rw [Real.dist_eq, hm, hn] at hy
  have : |m - n| < 1 := by exact_mod_cast hy
  rw [hm, hn, show m = n by rwa [Int.abs_lt_one_iff, sub_eq_zero] at this]

end Canon
