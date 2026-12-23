import Canon.Topology.NeighbourhoodBasis
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for neighbourhood bases

* Agreement with Mathlib: `B` is a neighbourhood basis at `x` exactly when the neighbourhood
  filter of `x` has the members of `B` as a basis.
* Examples: all neighbourhoods of a point; the open sets containing it; the open balls of radius
  `1 / (n + 1)` about a point of a metric space; the intervals `(-1/(n+1), 1/(n+1))` about `0` on
  the real line; a single open point.
* Non-examples on the real line at `0`: the empty collection, the whole line alone, the set `{0}`
  alone, the interval `(-1, 1)` alone, and the collection of all intervals `(-r, r)` with `r ≥ 1`.
* Properties: a neighbourhood basis is not empty and its members contain the point; it determines
  the neighbourhoods of the point, hence neighbourhood bases at all points determine the topology;
  continuity at a point can be tested on neighbourhood bases; in a topological group the
  translates of a neighbourhood basis at `1` form a neighbourhood basis at any point.
-/

namespace TopologicalSpace.IsNhdsBasisSanity

open Topology Set Filter
open scoped Pointwise

section General

variable {X : Type*} [TopologicalSpace X] {x : X} {B : Set (Set X)}

/-- A collection is a neighbourhood basis at `x` exactly when it is a basis, in the sense of
filters, of the neighbourhood filter of `x`. -/
theorem isNhdsBasis_iff_hasBasis :
    IsNhdsBasis x B ↔ (𝓝 x).HasBasis (· ∈ B) id := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun N => ⟨fun hN => ?_, ?_⟩⟩
    · obtain ⟨V, hV, hVN⟩ := h₂ N hN
      exact ⟨V, hV, hVN⟩
    · rintro ⟨V, hV, hVN⟩
      exact mem_of_superset (h₁ V hV) hVN
  · intro h
    refine ⟨fun V hV => h.mem_of_mem hV, fun N hN => ?_⟩
    obtain ⟨V, hV, hVN⟩ := h.mem_iff.1 hN
    exact ⟨V, hV, hVN⟩

/-- The collection of all neighbourhoods of a point is a neighbourhood basis at it. -/
theorem isNhdsBasis_setOf_mem_nhds : IsNhdsBasis x {N | N ∈ 𝓝 x} :=
  ⟨fun _ hV => hV, fun N hN => ⟨N, hN, Subset.rfl⟩⟩

/-- The open sets containing a point form a neighbourhood basis at it. -/
theorem isNhdsBasis_setOf_isOpen : IsNhdsBasis x {U | IsOpen U ∧ x ∈ U} := by
  refine ⟨fun U hU => hU.1.mem_nhds hU.2, fun N hN => ?_⟩
  obtain ⟨U, hUN, hU, hxU⟩ := mem_nhds_iff.1 hN
  exact ⟨U, ⟨hU, hxU⟩, hUN⟩

/-- A neighbourhood basis is not empty. -/
theorem nonempty_of_isNhdsBasis (h : IsNhdsBasis x B) : B.Nonempty := by
  obtain ⟨V, hV, -⟩ := h.2 univ univ_mem
  exact ⟨V, hV⟩

/-- Every member of a neighbourhood basis at `x` contains `x`. -/
theorem mem_of_isNhdsBasis (h : IsNhdsBasis x B) {V : Set X} (hV : V ∈ B) : x ∈ V :=
  mem_of_mem_nhds (h.1 V hV)

/-- A neighbourhood basis determines the neighbourhoods of the point: they are the sets that
contain a member of the basis. -/
theorem mem_nhds_iff_of_isNhdsBasis (h : IsNhdsBasis x B) {N : Set X} :
    N ∈ 𝓝 x ↔ ∃ V ∈ B, V ⊆ N :=
  ⟨h.2 N, fun ⟨V, hV, hVN⟩ => mem_of_superset (h.1 V hV) hVN⟩

/-- A collection of neighbourhoods of `x` that contains a neighbourhood basis at `x` is again a
neighbourhood basis at `x`. -/
theorem isNhdsBasis_of_subset {B' : Set (Set X)} (h : IsNhdsBasis x B) (hBB' : B ⊆ B')
    (hB' : ∀ V ∈ B', V ∈ 𝓝 x) : IsNhdsBasis x B' := by
  refine ⟨hB', fun N hN => ?_⟩
  obtain ⟨V, hV, hVN⟩ := h.2 N hN
  exact ⟨V, hBB' hV, hVN⟩

/-- The one-element collection `{{x}}` is a neighbourhood basis at `x` exactly when the point `x`
is open. -/
theorem isNhdsBasis_singleton_singleton_iff : IsNhdsBasis x {{x}} ↔ IsOpen ({x} : Set X) := by
  constructor
  · intro h
    have hx : ({x} : Set X) ∈ 𝓝 x := h.1 {x} rfl
    obtain ⟨U, hUx, hU, hxU⟩ := mem_nhds_iff.1 hx
    have : U = {x} := Subset.antisymm hUx (singleton_subset_iff.2 hxU)
    exact this ▸ hU
  · intro h
    refine ⟨fun V hV => ?_, fun N hN => ⟨{x}, rfl, ?_⟩⟩
    · rw [mem_singleton_iff.1 hV]
      exact h.mem_nhds rfl
    · exact singleton_subset_iff.2 (mem_of_mem_nhds hN)

/-- Continuity at a point can be tested on neighbourhood bases at the point and at its image. -/
theorem continuousAt_iff_of_isNhdsBasis {Y : Type*} [TopologicalSpace Y] {f : X → Y}
    {C : Set (Set Y)} (hB : IsNhdsBasis x B) (hC : IsNhdsBasis (f x) C) :
    ContinuousAt f x ↔ ∀ W ∈ C, ∃ V ∈ B, f '' V ⊆ W := by
  constructor
  · intro hf W hW
    obtain ⟨V, hV, hVW⟩ := hB.2 (f ⁻¹' W) (hf (hC.1 W hW))
    exact ⟨V, hV, image_subset_iff.2 hVW⟩
  · intro h N hN
    obtain ⟨W, hW, hWN⟩ := hC.2 N hN
    obtain ⟨V, hV, hVW⟩ := h W hW
    have hsub : V ⊆ f ⁻¹' N := fun y hy => hWN (hVW (mem_image_of_mem f hy))
    exact mem_map.2 (mem_of_superset (hB.1 V hV) hsub)

end General

section Topologies

variable {X : Type*}

/-- Two topologies on a set that have a common neighbourhood basis at every point are equal:
fundamental systems of neighbourhoods of the points determine the topology. -/
theorem eq_of_isNhdsBasis (t₁ t₂ : TopologicalSpace X)
    (h : ∀ x : X, ∃ B : Set (Set X), @IsNhdsBasis X t₁ x B ∧ @IsNhdsBasis X t₂ x B) : t₁ = t₂ := by
  refine TopologicalSpace.ext_nhds fun x => ?_
  obtain ⟨B, h₁, h₂⟩ := h x
  ext N
  constructor
  · intro hN
    obtain ⟨V, hV, hVN⟩ := h₁.2 N hN
    exact mem_of_superset (h₂.1 V hV) hVN
  · intro hN
    obtain ⟨V, hV, hVN⟩ := h₂.2 N hN
    exact mem_of_superset (h₁.1 V hV) hVN

end Topologies

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- In a metric space the open balls of radius `1 / (n + 1)` about a point form a neighbourhood
basis at the point. -/
theorem isNhdsBasis_range_ball (x : X) :
    IsNhdsBasis x (range fun n : ℕ => Metric.ball x (1 / ((n : ℝ) + 1))) := by
  refine ⟨?_, fun N hN => ?_⟩
  · rintro V ⟨n, rfl⟩
    exact Metric.ball_mem_nhds x Nat.one_div_pos_of_nat
  · obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨_, ⟨n, rfl⟩, (Metric.ball_subset_ball hn.le).trans hεN⟩

end Metric

section Real

/-- On the real line the intervals `(-1/(n+1), 1/(n+1))` form a neighbourhood basis at `0`. -/
theorem isNhdsBasis_range_Ioo_zero :
    IsNhdsBasis (0 : ℝ) (range fun n : ℕ => Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1))) := by
  have h := isNhdsBasis_range_ball (0 : ℝ)
  have e : (fun n : ℕ => Metric.ball (0 : ℝ) (1 / ((n : ℝ) + 1))) =
      fun n : ℕ => Ioo (-(1 / ((n : ℝ) + 1))) (1 / ((n : ℝ) + 1)) := by
    funext n
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
  rwa [e] at h

/-- The empty collection is not a neighbourhood basis at `0` on the real line. -/
theorem not_isNhdsBasis_empty : ¬ IsNhdsBasis (0 : ℝ) ∅ := fun h => by
  obtain ⟨V, hV, -⟩ := h.2 univ univ_mem
  exact hV

/-- The whole real line alone is not a neighbourhood basis at `0`: the neighbourhood `(-1, 1)` of
`0` does not contain it. -/
theorem not_isNhdsBasis_singleton_univ : ¬ IsNhdsBasis (0 : ℝ) {univ} := fun h => by
  obtain ⟨V, hV, hVN⟩ := h.2 (Ioo (-1) 1) (Ioo_mem_nhds (by norm_num) (by norm_num))
  rw [mem_singleton_iff.1 hV] at hVN
  have : (2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := hVN (mem_univ 2)
  exact absurd this.2 (by norm_num)

/-- The set `{0}` alone is not a neighbourhood basis at `0` on the real line: it contains `0` and
lies in every neighbourhood of `0`, but it is not a neighbourhood of `0`. -/
theorem not_isNhdsBasis_singleton_singleton_zero : ¬ IsNhdsBasis (0 : ℝ) {{0}} := fun h => by
  have h0 : ({0} : Set ℝ) ∈ 𝓝 (0 : ℝ) := h.1 {0} rfl
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 h0
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have : ε / 2 = 0 := hεs hmem
  linarith

/-- The interval `(-1, 1)` alone is not a neighbourhood basis at `0` on the real line. -/
theorem not_isNhdsBasis_singleton_Ioo : ¬ IsNhdsBasis (0 : ℝ) {Ioo (-1) 1} := fun h => by
  obtain ⟨V, hV, hVN⟩ :=
    h.2 (Ioo (-(1 / 2)) (1 / 2)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  rw [mem_singleton_iff.1 hV] at hVN
  have : (3 / 4 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := hVN ⟨by norm_num, by norm_num⟩
  exact absurd this.2 (by norm_num)

/-- The intervals `(-r, r)` with `r ≥ 1` are neighbourhoods of `0` on the real line but do not
form a neighbourhood basis at `0`: none of them lies in `(-1/2, 1/2)`. -/
theorem not_isNhdsBasis_large_Ioo :
    ¬ IsNhdsBasis (0 : ℝ) {V | ∃ r : ℝ, 1 ≤ r ∧ V = Ioo (-r) r} := fun h => by
  obtain ⟨V, ⟨r, hr, rfl⟩, hVN⟩ :=
    h.2 (Ioo (-(1 / 2)) (1 / 2)) (Ioo_mem_nhds (by norm_num) (by norm_num))
  have : (3 / 4 : ℝ) ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    hVN ⟨by linarith, by linarith⟩
  exact absurd this.2 (by norm_num)

end Real

section Group

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group, the left translates by `a` of a neighbourhood basis at `1` form a
neighbourhood basis at `a`. -/
theorem isNhdsBasis_image_smul {B : Set (Set G)} (h : IsNhdsBasis (1 : G) B) (a : G) :
    IsNhdsBasis a ((fun V : Set G => a • V) '' B) := by
  refine ⟨?_, fun N hN => ?_⟩
  · rintro _ ⟨V, hV, rfl⟩
    have := smul_mem_nhds_smul a (h.1 V hV)
    rwa [smul_eq_mul, mul_one] at this
  · have hN' : a⁻¹ • N ∈ 𝓝 (1 : G) := by
      have := smul_mem_nhds_smul a⁻¹ hN
      rwa [smul_eq_mul, inv_mul_cancel] at this
    obtain ⟨V, hV, hVN⟩ := h.2 _ hN'
    refine ⟨a • V, ⟨V, hV, rfl⟩, ?_⟩
    have := smul_set_mono (a := a) hVN
    rwa [smul_inv_smul] at this

end Group

end TopologicalSpace.IsNhdsBasisSanity
