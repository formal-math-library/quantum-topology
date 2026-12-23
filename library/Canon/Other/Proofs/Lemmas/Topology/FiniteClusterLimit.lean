import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Limits at an end of an interval from finitely many cluster points

A path in a compact set whose possible limits at an end form a finite set has a limit there.
-/

open Set Filter
open scoped Topology

namespace Canon

/-- Along a connected set of parameters a map into a compact set has a limit when its possible
limits form a finite set. -/
theorem exists_tendsto_of_finite_clusterPt {X : Type*} [TopologicalSpace X] [T2Space X]
    {K C : Set X} (hK : IsCompact K) (hC : C.Finite) {f : ℝ → X}
    (hf : ContinuousOn f (Ioo 0 1)) (hfK : MapsTo f (Ioo 0 1) K)
    (hcl : ∀ z, MapClusterPt z (𝓝[>] 0) f → z ∈ C) :
    ∃ c ∈ C, Tendsto f (𝓝[>] 0) (𝓝 c) := by
  obtain ⟨U, hU, hdis⟩ := hC.t2_separation
  have hK' : ∀ᶠ s in 𝓝[>] (0 : ℝ), f s ∈ K :=
    Filter.mem_of_superset (Ioo_mem_nhdsGT one_pos) fun s hs => hfK hs
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) 1 ∧ ∃ c ∈ C, f s ∈ U c := by
    refine Eventually.and (Ioo_mem_nhdsGT one_pos) ?_
    by_contra h
    rw [not_eventually] at h
    obtain ⟨z, ⟨-, hz⟩, hcz⟩ := (hK.diff (isOpen_biUnion fun c (_ : c ∈ C) =>
      (hU c).2)).exists_mapClusterPt_of_frequently (l := 𝓝[>] (0 : ℝ))
      (f := f) ((h.and_eventually hK').mono fun s hs => ⟨hs.2, by
        simpa only [mem_iUnion, exists_prop] using hs.1⟩)
    exact hz (mem_biUnion (hcl z hcz) (hU z).1)
  obtain ⟨δ, hδ, hnear⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  have hδ0 : (0 : ℝ) < δ := hδ
  obtain ⟨c, hc, hfc⟩ := (hnear (show δ / 2 ∈ Ioo 0 δ by constructor <;> linarith)).2
  have hall : f '' Ioo 0 δ ⊆ U c := by
    refine (isPreconnected_Ioo.image f (hf.mono fun s hs =>
      (hnear hs).1)).subset_left_of_subset_union
      (v := ⋃ c' ∈ C \ {c}, U c') (hU c).2 (isOpen_biUnion fun c' _ => (hU c').2) ?_ ?_
      ⟨_, mem_image_of_mem f (show δ / 2 ∈ Ioo 0 δ by constructor <;> linarith), hfc⟩
    · exact disjoint_iUnion₂_right.2 fun c' hc' => hdis hc hc'.1 (Ne.symm hc'.2)
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨c', hc', h⟩ := (hnear hs).2
      rcases eq_or_ne c' c with rfl | hne
      · exact Or.inl h
      · exact Or.inr (mem_biUnion ⟨hc', hne⟩ h)
  refine ⟨c, hc, hK.tendsto_nhds_of_unique_mapClusterPt hK' fun z _ hz => ?_⟩
  by_contra hne
  have hzb : z ∈ closure (U c) := isClosed_closure.mem_of_mapClusterPt hz
    (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ0) fun s hs =>
      subset_closure (hall (mem_image_of_mem f hs)))
  exact ((hdis hc (hcl z hz) (Ne.symm hne)).closure_left (hU z).2).notMem_of_mem_left hzb (hU z).1

end Canon
