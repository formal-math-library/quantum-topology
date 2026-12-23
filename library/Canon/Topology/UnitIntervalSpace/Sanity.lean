import Canon.Topology.UnitIntervalSpace
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace UnitIntervalSpaceSanity

open Topology

/-- The points are exactly the reals between `0` and `1`, both bounds included. -/
theorem exists_coe_eq_iff (t : ℝ) : (∃ x : UnitInterval, (x : ℝ) = t) ↔ 0 ≤ t ∧ t ≤ 1 :=
  ⟨fun ⟨x, hx⟩ => hx ▸ x.2, fun h => ⟨⟨t, h⟩, rfl⟩⟩

/-- The underlying set is Mathlib's `unitInterval`. -/
theorem eq_unitInterval : UnitInterval = ↥unitInterval :=
  rfl

/-- The topology is the one induced from the real line by the inclusion. -/
theorem topology_eq_induced :
    (inferInstance : TopologicalSpace UnitInterval) =
      TopologicalSpace.induced (Subtype.val : UnitInterval → ℝ) inferInstance :=
  rfl

/-- The inclusion into the real line is a closed embedding. -/
theorem isClosedEmbedding_coe : IsClosedEmbedding (Subtype.val : UnitInterval → ℝ) :=
  isClosed_Icc.isClosedEmbedding_subtypeVal

/-- Example: the left endpoint `0` is a point. -/
theorem zero_mem : ∃ x : UnitInterval, (x : ℝ) = 0 :=
  ⟨⟨0, le_refl 0, zero_le_one⟩, rfl⟩

/-- Example: the right endpoint `1` is a point. -/
theorem one_mem : ∃ x : UnitInterval, (x : ℝ) = 1 :=
  ⟨⟨1, zero_le_one, le_refl 1⟩, rfl⟩

/-- Example: the midpoint `1/2` is a point. -/
theorem half_mem : ∃ x : UnitInterval, (x : ℝ) = 1 / 2 :=
  ⟨⟨1 / 2, by norm_num, by norm_num⟩, rfl⟩

/-- Non-example: `2` is not a point. -/
theorem two_not_mem : ¬ ∃ x : UnitInterval, (x : ℝ) = 2 := by
  rintro ⟨x, hx⟩
  have := x.2.2
  linarith

/-- Non-example: `-1/2` is not a point. -/
theorem neg_half_not_mem : ¬ ∃ x : UnitInterval, (x : ℝ) = -1 / 2 := by
  rintro ⟨x, hx⟩
  have := x.2.1
  linarith

/-- The unit interval is compact; an open or half-open interval would not be. -/
theorem compactSpace : CompactSpace UnitInterval :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The unit interval is path-connected: the straight segment joins any two points. -/
theorem pathConnectedSpace : PathConnectedSpace UnitInterval :=
  isPathConnected_iff_pathConnectedSpace.mp
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_refl 0, zero_le_one⟩)

/-- The unit interval is a Hausdorff space. -/
theorem t2Space : T2Space UnitInterval :=
  inferInstance

/-- The topology is not discrete: the singleton of the point `0` is not open. -/
theorem not_isOpen_singleton_zero :
    ¬ IsOpen ({⟨0, le_refl 0, zero_le_one⟩} : Set UnitInterval) := by
  intro h
  have hconn : ConnectedSpace UnitInterval := inferInstance
  have hc : IsClopen ({⟨0, le_refl 0, zero_le_one⟩} : Set UnitInterval) :=
    ⟨isClosed_singleton, h⟩
  rcases isClopen_iff.mp hc with h0 | h1
  · exact Set.singleton_ne_empty _ h0
  · have hm : (⟨1, zero_le_one, le_refl 1⟩ : UnitInterval) ∈
        ({⟨0, le_refl 0, zero_le_one⟩} : Set UnitInterval) := h1 ▸ Set.mem_univ _
    have := congrArg Subtype.val (Set.mem_singleton_iff.mp hm)
    norm_num at this

/-- Every point has a greatest point above it, namely `1`: the interval is closed on the right. -/
theorem exists_greatest : ∃ m : UnitInterval, ∀ x : UnitInterval, (x : ℝ) ≤ m :=
  ⟨⟨1, zero_le_one, le_refl 1⟩, fun x => x.2.2⟩

/-- The flip `t ↦ 1 - t` maps the unit interval to itself. -/
theorem one_sub_mem (x : UnitInterval) : ∃ y : UnitInterval, (y : ℝ) = 1 - x :=
  ⟨⟨1 - x, by linarith [x.2.2], by linarith [x.2.1]⟩, rfl⟩

end UnitIntervalSpaceSanity
