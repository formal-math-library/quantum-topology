import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# Spaces covered by finitely many arcs

A space covered by finitely many arcs, that is by ranges of open embeddings of the line, has
finitely many components, each homeomorphic to the line or to the circle: in a component two arcs
that meet lie in one arc unless the component is a circle, so one arc takes up the whole of it.

## Main results

* `Canon.finite_connectedComponents_of_arcs`
* `Canon.nonempty_homeomorph_real_or_circle_of_arcs`
-/

noncomputable section

open Set Topology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι] {g : ι → ℝ → X}

/-- A space covered by finitely many arcs has finitely many components. -/
theorem finite_connectedComponents_of_arcs (hg : ∀ i, IsOpenEmbedding (g i))
    (hcov : ⋃ i, range (g i) = univ) : Finite (ConnectedComponents X) := by
  refine Finite.of_surjective (fun i ↦ ConnectedComponents.mk (g i 0)) fun q ↦ ?_
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe q
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 (hcov.ge (mem_univ x))
  exact ⟨i, ConnectedComponents.coe_eq_coe'.2
    ((isPreconnected_range (hg i).continuous).subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩)⟩

/-- In a space covered by finitely many arcs every component is a line or a circle. -/
theorem nonempty_homeomorph_real_or_circle_of_arcs [T2Space X] (hg : ∀ i, IsOpenEmbedding (g i))
    (hcov : ⋃ i, range (g i) = univ) (x : X) :
    Nonempty (connectedComponent x ≃ₜ ℝ) ∨ Nonempty (connectedComponent x ≃ₜ Circle) := by
  classical
  have := Fintype.ofFinite ι
  have hX : HasArcs X := fun y ↦ by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov.ge (mem_univ y))
    exact ⟨g i, hg i, hi⟩
  have := hX.locallyConnectedSpace
  set C := connectedComponent x
  have hC : IsOpenEmbedding (Subtype.val : C → X) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  refine or_iff_not_imp_right.2 fun hno ↦ ?_
  -- the arcs meeting the component lie in it
  let J : Set ι := {i | (range (g i) ∩ C).Nonempty}
  have hsub : ∀ i : J, ∀ s, g i s ∈ C := fun i s ↦ by
    obtain ⟨y, hy, hyC⟩ := i.2
    show g i s ∈ connectedComponent x
    rw [connectedComponent_eq hyC]
    exact (isPreconnected_range (hg i).continuous).subset_connectedComponent hy ⟨s, rfl⟩
  let k : J → ℝ → C := fun i s ↦ ⟨g i s, hsub i s⟩
  have hk : ∀ i, IsOpenEmbedding (k i) := fun i ↦
    IsOpenEmbedding.of_comp (f := k i) (g := (Subtype.val : C → X)) hC (hg i)
  have hkcov : ∀ y : C, ∃ i, y ∈ range (k i) := fun y ↦ by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 (hcov.ge (mem_univ y.1))
    exact ⟨⟨i, g i t, ⟨t, rfl⟩, ht ▸ y.2⟩, t, Subtype.ext ht⟩
  have hA : HasArcs C := fun y ↦ (hkcov y).imp' k fun i hi ↦ ⟨hk i, hi⟩
  -- a largest family of arcs lying in one arc
  let good : Finset (Finset J) := Finset.univ.filter fun s ↦
    ∃ G : ℝ → C, IsOpenEmbedding G ∧ ∀ i ∈ s, range (k i) ⊆ range G
  obtain ⟨i₀, -⟩ := hkcov ⟨x, mem_connectedComponent⟩
  have hne : good.Nonempty :=
    ⟨{i₀}, Finset.mem_filter.2 ⟨Finset.mem_univ _, k i₀, hk i₀, fun i hi ↦
      (Finset.mem_singleton.1 hi) ▸ subset_rfl⟩⟩
  obtain ⟨s, hs, hmax⟩ := good.exists_max_image Finset.card hne
  obtain ⟨-, G, hG, hGs⟩ := Finset.mem_filter.1 hs
  suffices h : range G = univ from
    ⟨((Homeomorph.Set.univ C).symm.trans (Homeomorph.setCongr h.symm)).trans
      hG.isEmbedding.toHomeomorph.symm⟩
  by_contra hGU
  -- some arc outside the family meets it
  obtain ⟨j, hjs, hmeet⟩ : ∃ j, j ∉ s ∧ (range G ∩ range (k j)).Nonempty := by
    by_contra! h
    refine hGU (IsClopen.eq_univ ⟨⟨?_⟩, hG.isOpen_range⟩ (range_nonempty G))
    refine isOpen_iff_forall_mem_open.2 fun y hy ↦ ?_
    obtain ⟨j, hj⟩ := hkcov y
    exact ⟨range (k j), fun z hz hzG ↦ (h j fun hjs ↦ hy (hGs j hjs hj)).subset ⟨hzG, hz⟩,
      (hk j).isOpen_range, hj⟩
  obtain ⟨G', hG', hGG', hjG'⟩ := (hA.arc_or_circle hG (hk j) hmeet).resolve_right hno
  have hmem : insert j s ∈ good := Finset.mem_filter.2 ⟨Finset.mem_univ _, G', hG', fun i hi ↦ by
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hjG', (hGs i hi).trans hGG']⟩
  have := hmax _ hmem
  rw [Finset.card_insert_of_notMem hjs] at this
  omega

end Canon

end
