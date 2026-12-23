import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanAnnulus

/-!
# An enclosing curve among finitely many

If finitely many disjoint compact sets together cut a point off from infinity, one of them does it
alone. A Jordan curve which cuts a point off bounds an embedded closed disc centred at the point.
-/

noncomputable section

open Complex Set Metric Bornology Function
open scoped Topology

namespace Canon

/-- If the union of finitely many disjoint compact sets cuts `a` off from infinity, then one of
them does. -/
theorem exists_isBounded_connectedComponentIn {ι : Type*} [Finite ι] {K : ι → Set ℂ}
    (hK : ∀ i, IsCompact (K i)) (hd : Pairwise (Disjoint on K)) {a : ℂ} (ha : a ∉ ⋃ i, K i)
    (hb : IsBounded (connectedComponentIn (⋃ i, K i)ᶜ a)) :
    ∃ i, IsBounded (connectedComponentIn (K i)ᶜ a) := by
  classical
  by_contra! h
  have := Fintype.ofFinite ι
  have hU : IsCompact (⋃ i, K i) := isCompact_iUnion hK
  obtain ⟨b, hbU, hbB⟩ : ∃ b, b ∈ (⋃ i, K i)ᶜ ∧
      ¬ IsBounded (connectedComponentIn (⋃ i, K i)ᶜ b) := by
    obtain ⟨R, hR⟩ := hU.isBounded.subset_closedBall 0
    obtain ⟨b, hb'⟩ : ((closedBall 0 R : Set ℂ)ᶜ).Nonempty := by
      rw [nonempty_compl]
      exact fun h ↦ NormedSpace.unbounded_univ ℝ ℂ (h ▸ isBounded_closedBall)
    refine ⟨b, fun h ↦ hb' (hR h), fun h' ↦ NormedSpace.unbounded_univ ℝ ℂ ?_⟩
    rw [← union_compl_self (closedBall (0 : ℂ) R)]
    exact isBounded_closedBall.union (h'.subset
      ((isPreconnected_compl_closedBall 0 R).subset_connectedComponentIn hb'
        (compl_subset_compl.2 hR)))
  have hone : ∀ i, a ∈ connectedComponentIn (K i)ᶜ b := fun i ↦ by
    rw [← connectedComponentIn_eq_of_not_isBounded (hK i).isBounded (h i)
      fun h' ↦ hbB (h'.subset (connectedComponentIn_mono b
        (compl_subset_compl.2 (subset_iUnion K i))))]
    exact mem_connectedComponentIn fun h' ↦ ha (mem_iUnion_of_mem i h')
  have hall : ∀ s : Finset ι, a ∈ connectedComponentIn (⋃ i ∈ s, K i)ᶜ b := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [connectedComponentIn_univ]
    | insert i s hi ih =>
      rw [Finset.set_biUnion_insert]
      refine mem_connectedComponentIn_compl_union (hK i)
        (s.isCompact_biUnion fun j _ ↦ hK j) ?_ (hone i) ih
      rw [Disjoint.inter_eq (disjoint_iUnion₂_right.2 fun j hj ↦
        hd (ne_of_mem_of_not_mem hj hi).symm)]
      exact isPreconnected_empty
  have hfin := hall Finset.univ
  rw [show (⋃ i ∈ (Finset.univ : Finset ι), K i) = ⋃ i, K i by simp] at hfin
  exact hbB (connectedComponentIn_eq hfin ▸ hb)

variable {γ : Circle → ℂ} {a : ℂ}

/-- A Jordan curve which cuts `a` off from infinity bounds an embedded closed disc centred
at `a`. -/
theorem exists_jordan_disc_centred (hγ : Continuous γ) (hinj : Injective γ) (ha : a ∉ range γ)
    (hb : IsBounded (connectedComponentIn (range γ)ᶜ a)) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      F '' sphere 0 1 = range γ ∧ F '' ball 0 1 = connectedComponentIn (range γ)ᶜ a ∧
      F 0 = a := by
  obtain ⟨F, hFc, hFi, hFS, hFB, -⟩ := exists_jordan_disc_of_isBounded hγ hinj ha hb
  obtain ⟨w, hw, hwa⟩ : a ∈ F '' ball 0 1 := hFB ▸ mem_connectedComponentIn ha
  rw [mem_ball_zero_iff] at hw
  have hw' : ‖-w‖ < 1 := by rwa [norm_neg]
  have hmap : ∀ {v : ℂ}, ‖v‖ < 1 → ∀ z, ‖z‖ < 1 → ‖discShift v z‖ < 1 := fun hv z hz ↦
    norm_discShift_lt_one hv hz
  have hcb : MapsTo (discShift (-w)) (closedBall 0 1) (closedBall 0 1) := fun z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rcases hz.lt_or_eq with h | h
    · exact (hmap hw' z h).le
    · exact (norm_discShift_eq_one hw' h).le
  have hleft : ∀ z, ‖z‖ ≤ 1 → discShift (-w) (discShift w z) = z :=
    fun z hz ↦ discShift_neg_discShift hw hz
  have hright : ∀ z, ‖z‖ ≤ 1 → discShift w (discShift (-w) z) = z := fun z hz ↦ by
    simpa using discShift_neg_discShift hw' hz
  refine ⟨F ∘ discShift (-w), hFc.comp (continuousOn_discShift hw') hcb,
    hFi.comp (fun x hx y hy h ↦ ?_) hcb, ?_, ?_, ?_⟩
  · rw [← hright x (mem_closedBall_zero_iff.1 hx), h, hright y (mem_closedBall_zero_iff.1 hy)]
  · rw [image_comp, ← hFS]
    refine congrArg _ (Subset.antisymm ?_ fun z hz ↦ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      simpa using norm_discShift_eq_one hw' (mem_sphere_zero_iff_norm.1 hz)
    · rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_discShift_eq_one hw hz), hleft z hz.le⟩
  · rw [image_comp, ← hFB]
    refine congrArg _ (Subset.antisymm ?_ fun z hz ↦ ?_)
    · rintro _ ⟨z, hz, rfl⟩
      simpa using hmap hw' z (mem_ball_zero_iff.1 hz)
    · rw [mem_ball_zero_iff] at hz
      exact ⟨_, mem_ball_zero_iff.2 (hmap hw z hz), hleft z hz.le⟩
  · simp [discShift, hwa]

end Canon
