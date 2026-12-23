import Canon.Other.Proofs.Lemmas.Topology.LoopsThroughCover
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Two regions joined by a band

Two simply connected open sets meeting in a path connected set have a simply connected union. So
filling in a wall between two different simply connected regions, along a band whose two halves
lie in them, leaves all regions simply connected.

## Main results

* `Canon.isSimplyConnected_union`
* `Canon.isSimplyConnected_component_union_band`
* `Canon.isPreconnected_of_bands`
-/

noncomputable section

open Set Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Two open simply connected sets meeting in a path connected set have a simply connected union. -/
theorem isSimplyConnected_union {A B : Set X} (hA : IsOpen A) (hB : IsOpen B)
    (hAs : IsSimplyConnected A) (hBs : IsSimplyConnected B) (hi : IsPathConnected (A ∩ B)) :
    IsSimplyConnected (A ∪ B) := by
  have hval : IsEmbedding (Subtype.val : ↥(A ∪ B) → X) := IsEmbedding.subtypeVal
  have himg : ∀ T, T ⊆ A ∪ B → Subtype.val '' (Subtype.val ⁻¹' T : Set ↥(A ∪ B)) = T :=
    fun T h => by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 h]
  set U : Set ↥(A ∪ B) := Subtype.val ⁻¹' A
  set V : Set ↥(A ∪ B) := Subtype.val ⁻¹' B
  have hUs : IsSimplyConnected U :=
    hval.isSimplyConnected_image.1 ((himg A subset_union_left).symm ▸ hAs)
  have hVs : IsSimplyConnected V :=
    hval.isSimplyConnected_image.1 ((himg B subset_union_right).symm ▸ hBs)
  have hUV : IsPathConnected (U ∩ V) := hval.isInducing.isPathConnected_iff.2
    ((himg (A ∩ B) (inter_subset_left.trans subset_union_left)).symm ▸ hi)
  obtain ⟨x₀, hx₀⟩ := hVs.nonempty
  refine simplyConnectedSpace_of_union (hA.preimage continuous_subtype_val)
    (hB.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2) hUs hVs.isPathConnected
    hUV hx₀ fun γ hγ => ?_
  obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hVs).2 x₀ γ
    fun t => hγ (mem_range_self t)
  exact ⟨F⟩

private theorem mem_of_mem_component {U : Set X} {w y z : X} (hy : y ∈ U)
    (hz : z ∈ connectedComponentIn U y) (h : z ∈ connectedComponentIn U w) :
    y ∈ connectedComponentIn U w := by
  rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hz]
  exact mem_connectedComponentIn hy

variable [LocallyConnectedSpace X]

/-- When a band joins two different regions along a wall and the regions and the band are simply
connected, so are the regions left when the wall is filled in. -/
theorem isSimplyConnected_component_union_band {U B B₁ B₂ : Set X} (hU : IsOpen U) (hB : IsOpen B)
    (hcap : B ∩ U = B₁ ∪ B₂) (hBs : IsSimplyConnected B) (hB₁ : IsPathConnected B₁)
    (hB₂ : IsPathConnected B₂) {w₁ w₂ : X} (hw₁ : w₁ ∈ B₁) (hw₂ : w₂ ∈ B₂)
    (hne : connectedComponentIn U w₁ ≠ connectedComponentIn U w₂)
    (hsc : ∀ x ∈ U, IsSimplyConnected (connectedComponentIn U x)) {x : X} (hx : x ∈ U ∪ B) :
    IsSimplyConnected (connectedComponentIn (U ∪ B) x) := by
  set W₁ := connectedComponentIn U w₁
  set W₂ := connectedComponentIn U w₂
  have h₁U : B₁ ⊆ U := fun y hy => (hcap.superset (.inl hy)).2
  have h₂U : B₂ ⊆ U := fun y hy => (hcap.superset (.inr hy)).2
  have hs₁ : B₁ ⊆ W₁ := hB₁.isConnected.isPreconnected.subset_connectedComponentIn hw₁ h₁U
  have hs₂ : B₂ ⊆ W₂ := hB₂.isConnected.isPreconnected.subset_connectedComponentIn hw₂ h₂U
  have hdis : Disjoint W₁ W₂ := disjoint_left.2 fun z hz₁ hz₂ =>
    hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  have hsub : ∀ w, connectedComponentIn U w ⊆ U := fun w => connectedComponentIn_subset _ _
  have hi₁ : W₁ ∩ B = B₁ := Subset.antisymm (fun z hz => by
    refine (hcap.subset ⟨hz.2, hsub _ hz.1⟩).resolve_right fun h => ?_
    exact disjoint_left.1 hdis hz.1 (hs₂ h)) fun z hz => ⟨hs₁ hz, (hcap.superset (.inl hz)).1⟩
  have h1 : IsSimplyConnected (W₁ ∪ B) :=
    isSimplyConnected_union hU.connectedComponentIn hB (hsc _ (h₁U hw₁)) hBs (hi₁.symm ▸ hB₁)
  have hi₂ : (W₁ ∪ B) ∩ W₂ = B₂ := Subset.antisymm (fun z ⟨hz, hz₂⟩ => by
    rcases hz with hz | hz
    · exact absurd hz₂ (disjoint_left.1 hdis hz)
    · exact (hcap.subset ⟨hz, hsub _ hz₂⟩).resolve_left fun h =>
        disjoint_left.1 hdis (hs₁ h) hz₂)
    fun z hz => ⟨.inr (hcap.superset (.inr hz)).1, hs₂ hz⟩
  have hnew : IsSimplyConnected (W₁ ∪ B ∪ W₂) :=
    isSimplyConnected_union (hU.connectedComponentIn.union hB) hU.connectedComponentIn h1
      (hsc _ (h₂U hw₂)) (hi₂.symm ▸ hB₂)
  set Y := W₁ ∪ B ∪ W₂
  have hYU : Y ⊆ U ∪ B := union_subset (union_subset ((hsub _).trans subset_union_left)
    subset_union_right) ((hsub _).trans subset_union_left)
  set R := U \ (W₁ ∪ W₂)
  have hR : IsOpen R := isOpen_iff_forall_mem_open.2 fun y hy =>
    ⟨connectedComponentIn U y, fun z hz => ⟨hsub _ hz, fun h => hy.2 (h.imp
      (mem_of_mem_component hy.1 hz) (mem_of_mem_component hy.1 hz))⟩,
      hU.connectedComponentIn, mem_connectedComponentIn hy.1⟩
  have hYR : Disjoint Y R := disjoint_left.2 fun z hz hzR => by
    rcases hz with (hz | hz) | hz
    · exact hzR.2 (.inl hz)
    · exact hzR.2 ((hcap.subset ⟨hz, hzR.1⟩).imp (@hs₁ z) (@hs₂ z))
    · exact hzR.2 (.inr hz)
  have hcov : U ∪ B ⊆ Y ∪ R := fun z hz => by
    by_cases hzY : z ∈ Y
    · exact .inl hzY
    · exact .inr ⟨hz.resolve_right fun h => hzY (.inl (.inr h)),
        fun h => hzY (h.elim (fun h' => .inl (.inl h')) .inr)⟩
  have hYo : IsOpen Y := (hU.connectedComponentIn.union hB).union hU.connectedComponentIn
  have hpre : IsPreconnected (connectedComponentIn (U ∪ B) x) := isPreconnected_connectedComponentIn
  rcases hpre.subset_or_subset hYo hR hYR ((connectedComponentIn_subset _ _).trans hcov)
    with h | h
  · rw [show connectedComponentIn (U ∪ B) x = Y from Subset.antisymm h
      (hnew.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn
        (h (mem_connectedComponentIn hx)) hYU)]
    exact hnew
  · have hxR := h (mem_connectedComponentIn hx)
    rw [show connectedComponentIn (U ∪ B) x = connectedComponentIn U x from Subset.antisymm
      (hpre.subset_connectedComponentIn (mem_connectedComponentIn hx)
        (h.trans fun z hz => hz.1)) (connectedComponentIn_mono x subset_union_left)]
    exact hsc _ hxR.1

/-- When bands fill the walls of an open set to a preconnected one and the halves of each lie in
one region, the open set is preconnected. -/
theorem isPreconnected_of_bands {U : Set X} (hU : IsOpen U) {ι : Type*} {B : ι → Set X}
    (hB : ∀ i, IsOpen (B i)) (hd : Pairwise fun i j => Disjoint (B i \ U) (B j))
    {w : ι → X} (hw : ∀ i, w i ∈ B i ∩ U)
    (hone : ∀ i, B i ∩ U ⊆ connectedComponentIn U (w i))
    (hall : IsPreconnected (U ∪ ⋃ i, B i)) : IsPreconnected U := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact isPreconnected_empty
  set W := connectedComponentIn U x
  set Y := W ∪ ⋃ i ∈ {i | w i ∈ W}, B i
  set Z := (U \ W) ∪ ⋃ i ∈ {i | w i ∉ W}, B i
  have hWsame : ∀ {i z}, w i ∈ W → z ∈ B i ∩ U → z ∈ W := fun hi hz => by
    have := hone _ hz
    rwa [← connectedComponentIn_eq hi] at this
  have hWother : ∀ {i z}, w i ∉ W → z ∈ B i ∩ U → z ∉ W := fun {i z} hi hz hzW =>
    hi (mem_of_mem_component (hw i).2 (hone i hz) hzW)
  have hY : IsOpen Y := hU.connectedComponentIn.union (isOpen_biUnion fun i _ => hB i)
  have hZ : IsOpen Z := by
    refine IsOpen.union (isOpen_iff_forall_mem_open.2 fun y hy => ?_)
      (isOpen_biUnion fun i _ => hB i)
    exact ⟨connectedComponentIn U y, fun z hz => ⟨connectedComponentIn_subset _ _ hz,
      fun hzW => hy.2 (mem_of_mem_component hy.1 hz hzW)⟩,
      hU.connectedComponentIn, mem_connectedComponentIn hy.1⟩
  have hYZ : Disjoint Y Z := disjoint_left.2 fun z hzY hzZ => by
    rcases hzY with hz | hz
    · rcases hzZ with hz' | hz'
      · exact hz'.2 hz
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz'
        exact hWother hi ⟨hzi, connectedComponentIn_subset _ _ hz⟩ hz
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz
      rcases hzZ with hz' | hz'
      · exact hz'.2 (hWsame hi ⟨hzi, hz'.1⟩)
      · obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz'
        by_cases hzU : z ∈ U
        · exact hWother hj ⟨hzj, hzU⟩ (hWsame hi ⟨hzi, hzU⟩)
        · exact disjoint_left.1 (hd (fun h : i = j => hj (h ▸ hi))) ⟨hzi, hzU⟩ hzj
  have hcov : U ∪ ⋃ i, B i ⊆ Y ∪ Z := by
    rintro z (hz | hz)
    · exact (em (z ∈ W)).imp .inl fun h => .inl ⟨hz, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
      exact (em (w i ∈ W)).imp (fun h => .inr (mem_iUnion₂.2 ⟨i, h, hi⟩))
        fun h => .inr (mem_iUnion₂.2 ⟨i, h, hi⟩)
  have hsub : U ∪ ⋃ i, B i ⊆ Y := hall.subset_left_of_subset_union hY hZ hYZ hcov
    ⟨x, .inl hx, .inl (mem_connectedComponentIn hx)⟩
  have : U = W := Subset.antisymm (fun z hz => by
    rcases hsub (.inl hz) with h | h
    · exact h
    · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 h
      exact hWsame hi ⟨hzi, hz⟩) (connectedComponentIn_subset _ _)
  exact this ▸ isPreconnected_connectedComponentIn

end Canon

end
