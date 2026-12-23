import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PuncturedExtension
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Complements of sets with flat boxes are path connected

In a connected space with small convex neighbourhoods, the complement of a closed set with flat
boxes is path connected: near every point the punctured neighbourhood is.

## Main results

* `Canon.isPathConnected_compl_of_hasFlatBoxes`
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {D : Set X}

/-- The complement of a closed set with flat boxes in a connected space with small convex
neighbourhoods is path connected. -/
theorem isPathConnected_compl_of_hasFlatBoxes [PreconnectedSpace X] (hX : HasConvexNhds X)
    (hDc : IsClosed D) (hD : HasFlatBoxes D) (hne : Dᶜ.Nonempty) : IsPathConnected Dᶜ := by
  -- punctured neighbourhoods that are path connected
  have hloc : ∀ x : X, ∃ O ∈ 𝓝 x, IsPathConnected (O ∩ Dᶜ) := fun x ↦ by
    by_cases hx : x ∈ D
    · obtain ⟨V, -, hxV, hV⟩ := hD x hx univ Filter.univ_mem
      refine ⟨V, hV.1.mem_nhds hxV, ?_⟩
      have h := (hV.isPathConnected_compl ⟨x, hxV, hx⟩).image continuous_subtype_val
      rwa [Subtype.image_preimage_coe, inter_comm] at h
    · obtain ⟨V, hVD, hV, hxV, hconv⟩ := hX x Dᶜ (hDc.isOpen_compl.mem_nhds hx)
      refine ⟨V, hV.mem_nhds hxV, ?_⟩
      rw [inter_eq_left.2 hVD]
      have := hconv.contractibleSpace ⟨x, hxV⟩
      exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  choose O hO hOpc using hloc
  obtain ⟨q, hq⟩ := hne
  let P : X → Prop := fun x ↦ ∀ y ∈ O x ∩ Dᶜ, JoinedIn Dᶜ y q
  have hP : IsLocallyConstant P := (IsLocallyConstant.iff_eventually_eq P).2 fun x ↦ by
    filter_upwards [interior_mem_nhds.2 (hO x)] with x' hx'
    obtain ⟨y, hy, hy'⟩ : ∃ y, y ∈ O x ∩ Dᶜ ∧ y ∈ O x' := by
      have hN : O x ∩ O x' ∈ 𝓝 x' :=
        Filter.inter_mem (mem_interior_iff_mem_nhds.1 hx') (hO x')
      by_cases hx'D : x' ∈ D
      · obtain ⟨V, hVN, hxV, hV⟩ := hD x' hx'D _ hN
        obtain ⟨y, hy⟩ := (hV.isPathConnected_compl ⟨x', hxV, hx'D⟩).nonempty
        exact ⟨y, ⟨(hVN hy).1, y.2⟩, (hVN hy).2⟩
      · exact ⟨x', ⟨interior_subset hx', hx'D⟩, mem_of_mem_nhds (hO x')⟩
    refine propext ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
    · exact (((hOpc x).joinedIn z hz y hy).mono inter_subset_right).trans (h y ⟨hy', hy.2⟩)
    · exact (((hOpc x').joinedIn z hz y ⟨hy', hy.2⟩).mono inter_subset_right).trans (h y hy)
  have hPq : P q := fun y hy ↦
    ((hOpc q).joinedIn y hy q ⟨mem_of_mem_nhds (hO q), hq⟩).mono inter_subset_right
  refine ⟨q, hq, fun {x} hx ↦ JoinedIn.symm ?_⟩
  exact (hP.apply_eq_of_preconnectedSpace q x ▸ hPq : P x) x ⟨mem_of_mem_nhds (hO x), hx⟩

end Canon
