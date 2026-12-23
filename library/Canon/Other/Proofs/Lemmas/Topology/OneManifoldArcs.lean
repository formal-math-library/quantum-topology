import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# One-manifolds without circles

In a space with arcs none of whose components is a circle two arcs that meet lie in one arc, so
each compact set is covered by finitely many disjoint arcs.

## Main results

* `Canon.HasArcs.exists_disjoint_arcs`
-/

noncomputable section

open Set Topology Function

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Two arcs that meet lie in one arc, if no component is a circle. -/
theorem HasArcs.exists_arc_superset (hX : HasArcs X)
    (hno : ∀ x : X, IsEmpty (connectedComponent x ≃ₜ Circle)) {f g : ℝ → X}
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g) (hne : (range f ∩ range g).Nonempty) :
    ∃ G : ℝ → X, IsOpenEmbedding G ∧ range f ⊆ range G ∧ range g ⊆ range G := by
  obtain ⟨x, hxf, hxg⟩ := hne
  have := hX.locallyConnectedSpace
  set C := connectedComponent x
  have hC : IsOpenEmbedding (Subtype.val : C → X) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have hsub : ∀ k : ℝ → X, IsOpenEmbedding k → x ∈ range k → ∀ s, k s ∈ C := fun k hk hx s ↦
    (isPreconnected_range hk.continuous).subset_connectedComponent hx ⟨s, rfl⟩
  have hemb : ∀ k : ℝ → X, (hk : IsOpenEmbedding k) → (hx : x ∈ range k) →
      IsOpenEmbedding fun s ↦ (⟨k s, hsub k hk hx s⟩ : C) := fun k hk hx ↦
    IsOpenEmbedding.of_comp (f := fun s ↦ (⟨k s, hsub k hk hx s⟩ : C))
      (g := (Subtype.val : C → X)) hC hk
  have hCA : HasArcs C := fun p ↦ by
    obtain ⟨k, hk, t, ht⟩ := hX p.1
    have hkC : ∀ s, k s ∈ C := fun s ↦ by
      show k s ∈ connectedComponent x
      rw [connectedComponent_eq p.2]
      exact (isPreconnected_range hk.continuous).subset_connectedComponent ⟨t, ht⟩ ⟨s, rfl⟩
    exact ⟨fun s ↦ ⟨k s, hkC s⟩, IsOpenEmbedding.of_comp (f := fun s ↦ (⟨k s, hkC s⟩ : C))
      (g := (Subtype.val : C → X)) hC hk, t, Subtype.ext ht⟩
  obtain ⟨G, hG, hfG, hgG⟩ := (hCA.arc_or_circle (hemb f hf hxf) (hemb g hg hxg) (by
    obtain ⟨s, rfl⟩ := hxf
    obtain ⟨t, ht⟩ := hxg
    exact ⟨_, ⟨s, rfl⟩, t, Subtype.ext ht⟩)).resolve_right
    (not_nonempty_iff.2 (hno x))
  exact ⟨Subtype.val ∘ G, hC.comp hG,
    range_subset_iff.2 fun s ↦ (hfG ⟨s, rfl⟩).imp fun r hr ↦ congrArg Subtype.val hr,
    range_subset_iff.2 fun s ↦ (hgG ⟨s, rfl⟩).imp fun r hr ↦ congrArg Subtype.val hr⟩

/-- A compact set in a space with arcs, none of whose components is a circle, is covered by
finitely many disjoint arcs. -/
theorem HasArcs.exists_disjoint_arcs (hX : HasArcs X)
    (hno : ∀ x : X, IsEmpty (connectedComponent x ≃ₜ Circle)) {K : Set X} (hK : IsCompact K) :
    ∃ (n : ℕ) (G : Fin n → ℝ → X), (∀ i, IsOpenEmbedding (G i)) ∧
      (Pairwise fun i j ↦ Disjoint (range (G i)) (range (G j))) ∧ K ⊆ ⋃ i, range (G i) := by
  classical
  let P : ℕ → Prop := fun n ↦ ∃ G : Fin n → ℝ → X,
    (∀ i, IsOpenEmbedding (G i)) ∧ K ⊆ ⋃ i, range (G i)
  have hex : ∃ n, P n := by
    choose g hg hmem using hX
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x ↦ range (g x))
      (fun x ↦ (hg x).isOpen_range) fun x _ ↦ mem_iUnion.2 ⟨x, hmem x⟩
    refine ⟨t.card, fun i ↦ g (t.equivFin.symm i), fun i ↦ hg _, fun y hy ↦ ?_⟩
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (ht hy)
    exact mem_iUnion.2 ⟨t.equivFin ⟨x, hx⟩, by simpa using hy⟩
  obtain ⟨G, hG, hcov⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, G, hG, fun i j hij ↦ disjoint_iff_inter_eq_empty.2 ?_, hcov⟩
  by_contra hne
  obtain ⟨H, hH, hiH, hjH⟩ :=
    hX.exists_arc_superset hno (hG i) (hG j) (nonempty_iff_ne_empty.2 hne)
  -- replacing the two arcs by one gives a smaller cover
  let t : Finset (Fin (Nat.find hex)) := Finset.univ.erase j
  let G' : t → ℝ → X := fun k ↦ if (k : Fin _) = i then H else G k
  refine Nat.find_min hex (m := t.card) ?_
    ⟨fun k ↦ G' (t.equivFin.symm k), fun k ↦ ?_, fun y hy ↦ ?_⟩
  · simp only [t, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_one_lt (Fin.pos j).ne'
  · simp only [G']
    split_ifs
    exacts [hH, hG _]
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hy)
    by_cases hkij : k = i ∨ k = j
    · refine mem_iUnion.2 ⟨t.equivFin ⟨i, by simp [t, hij]⟩, ?_⟩
      simp only [Equiv.symm_apply_apply, G', if_pos]
      rcases hkij with rfl | rfl
      exacts [hiH hk, hjH hk]
    · push Not at hkij
      exact mem_iUnion.2 ⟨t.equivFin ⟨k, by simp [t, hkij.2]⟩, by simpa [G', hkij.1] using hk⟩

end Canon

end
