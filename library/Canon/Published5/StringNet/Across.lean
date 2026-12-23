import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Paths across the boundary of a set

## Main definitions

* `Published5.StringNet.LeavesAcross`: a path leaves a set across its boundary.

## Main results

* `Published5.StringNet.LeavesAcross.of_continuousOn`: a path that is in a set before some time and
  away from it afterwards.
-/

open Set Topology Filter

universe s

namespace Published5.StringNet

variable {S : Type s} [TopologicalSpace S] {U : Set S} {γ : ℝ → S}

/-- A path leaves the set `U` across its boundary: it meets the boundary in one point, lies in `U`
before it and outside `U` and its boundary after it. -/
def LeavesAcross (U : Set S) (γ : ℝ → S) : Prop :=
  ∃ t ∈ Ioo (0 : ℝ) 1, γ t ∈ frontier U ∧ MapsTo γ (Ico 0 t) U ∧ MapsTo γ (Ioc t 1) (closure U)ᶜ

/-- A path that is in a set before some time and away from it afterwards crosses the boundary at
this time. -/
theorem LeavesAcross.of_continuousOn (hγ : ContinuousOn γ (Icc 0 1)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (h1 : MapsTo γ (Ico 0 t) U) (h2 : MapsTo γ (Ioc t 1) (closure U)ᶜ) :
    LeavesAcross U γ := by
  have hc : ContinuousAt γ t :=
    (hγ t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2)
  refine ⟨t, ht, ⟨?_, fun hi => ?_⟩, h1, h2⟩
  · refine mem_closure_of_tendsto
      (hc.tendsto.mono_left nhdsWithin_le_nhds : Tendsto γ (𝓝[<] t) _) ?_
    filter_upwards [Ico_mem_nhdsLT ht.1] with s hs using h1 hs
  · obtain ⟨s, hs, hs'⟩ := (((hc.tendsto.mono_left nhdsWithin_le_nhds :
      Tendsto γ (𝓝[>] t) _).eventually (isOpen_interior.mem_nhds hi)).and
        (Ioc_mem_nhdsGT ht.2)).exists
    exact h2 hs' (subset_closure (interior_subset hs))

end Published5.StringNet
