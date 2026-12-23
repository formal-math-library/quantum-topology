import Mathlib.Topology.Connected.Clopen

/-!
# Connectedness off a set with connected traces

A subset of a connected space is connected when it does not separate small neighbourhoods of the
points outside it.
-/

open Set Filter
open scoped Topology

namespace Canon

/-- A subset of a connected space is connected if about each point outside it some neighbourhood
meets it in a connected set with the point in the closure. -/
theorem isPreconnected_of_exists_nhds {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {U : Set Z}
    (h : ∀ z ∉ U, ∃ V ∈ 𝓝 z, IsPreconnected (V ∩ U) ∧ z ∈ closure (V ∩ U)) :
    IsPreconnected U := by
  intro u v hu hv hcov ⟨a, haU, hau⟩ ⟨b, hbU, hbv⟩
  by_contra hne
  have hdis : ∀ w ∈ U, w ∈ u → w ∉ v := fun w hw h1 h2 => hne ⟨w, hw, h1, h2⟩
  let P := {z | ∀ᶠ w in 𝓝 z, w ∈ U → w ∈ u}
  let P' := {z | ∀ᶠ w in 𝓝 z, w ∈ U → w ∈ v}
  have hcovP : univ ⊆ P ∪ P' := fun z _ => by
    by_cases hz : z ∈ U
    · rcases hcov hz with h1 | h1
      · exact .inl (mem_of_superset (hu.mem_nhds h1) fun w hw _ => hw)
      · exact .inr (mem_of_superset (hv.mem_nhds h1) fun w hw _ => hw)
    · obtain ⟨V, hV, hpc, -⟩ := h z hz
      rcases isPreconnected_iff_subset_of_disjoint.1 hpc u v hu hv
        (inter_subset_right.trans hcov)
        (eq_empty_of_forall_notMem fun w hw => hdis w hw.1.2 hw.2.1 hw.2.2) with h1 | h1
      · exact .inl (mem_of_superset hV fun w hw hwU => h1 ⟨hw, hwU⟩)
      · exact .inr (mem_of_superset hV fun w hw hwU => h1 ⟨hw, hwU⟩)
  obtain ⟨z, -, hz, hz'⟩ := isPreconnected_univ P P' isOpen_setOfPred_eventually_nhds
    isOpen_setOfPred_eventually_nhds hcovP
    ⟨a, trivial, mem_of_superset (hu.mem_nhds hau) fun w hw _ => hw⟩
    ⟨b, trivial, mem_of_superset (hv.mem_nhds hbv) fun w hw _ => hw⟩
  have hcl : z ∈ closure U := by
    by_cases hzU : z ∈ U
    · exact subset_closure hzU
    · obtain ⟨V, -, -, hzcl⟩ := h z hzU
      exact closure_mono inter_subset_right hzcl
  obtain ⟨w, hw, hwU⟩ := mem_closure_iff_nhds.1 hcl _ (hz.and hz')
  exact hdis w hwU (hw.1 hwU) (hw.2 hwU)

end Canon
