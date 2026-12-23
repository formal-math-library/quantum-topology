import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact

/-!
# Superlevel sets in components where a function is positive

If what of a set lies above each small level can be pushed above a given one within the set, then
above that level each path-connected component of the part where the function is positive has one
component.

## Main results

* `Canon.connectedComponentIn_inter_le_of_push`
-/

open Set Filter Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Above a level to which the parts above the smaller positive levels can be pushed, a
path-connected component of the part where a function is positive is one component. -/
theorem connectedComponentIn_inter_le_of_push {S : Set X} {u : X → ℝ} (hu : Continuous u)
    {b : ℝ} (hb : 0 < b)
    (hpush : ∀ a ∈ Ioc 0 b, ∃ r : X → X, Continuous r ∧ (∀ x, b ≤ u x → r x = x) ∧
      ∀ x ∈ S, a ≤ u x → r x ∈ S ∧ b ≤ u (r x))
    {x : X} (hx : x ∈ S ∩ {y | b ≤ u y})
    (hC : IsPathConnected (connectedComponentIn (S ∩ {y | 0 < u y}) x)) :
    connectedComponentIn (S ∩ {y | b ≤ u y}) x =
      connectedComponentIn (S ∩ {y | 0 < u y}) x ∩ {y | b ≤ u y} := by
  refine Subset.antisymm (fun y hy => ⟨?_, (connectedComponentIn_subset _ _ hy).2⟩) ?_
  · exact connectedComponentIn_mono x (inter_subset_inter_right _ fun z hz => hb.trans_le hz) hy
  rintro y ⟨hy, hyb⟩
  obtain ⟨γ, hγ⟩ := hC.joinedIn x
    (mem_connectedComponentIn (show x ∈ S ∩ {y | 0 < u y} from ⟨hx.1, hb.trans_le hx.2⟩)) y hy
  have hγS : ∀ t, γ t ∈ S ∧ 0 < u (γ t) :=
    fun t => (connectedComponentIn_subset (S ∩ {y | 0 < u y}) x (hγ t) : _)
  obtain ⟨q, -, hq⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hu.comp γ.continuous).continuousOn
  have hγa : ∀ t, min b (u (γ q)) ≤ u (γ t) := fun t =>
    (min_le_right _ _).trans (hq (mem_univ t))
  obtain ⟨r, hr, hfix, hmove⟩ :=
    hpush _ ⟨lt_min hb (hγS q).2, min_le_left _ _⟩
  refine ((isPreconnected_range γ.continuous).image r hr.continuousOn).subset_connectedComponentIn
    ⟨x, γ.source_mem_range, hfix x hx.2⟩ ?_ ⟨y, γ.target_mem_range, hfix y hyb⟩
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  exact hmove _ (hγS t).1 (hγa t)

end Canon
