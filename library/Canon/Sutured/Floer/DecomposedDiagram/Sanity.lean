/-
Tests for decomposed diagrams.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherNotions.SuturedFloer.DoubledDiagram
import Canon.Lemmas.FurtherNotions.SuturedFloer.StripCorners
import Canon.Lemmas.Sutured.Decomposition.PicturePairs
import Canon.Sutured.Floer.DecomposedDiagram
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Tests for decomposed diagrams

Every surface diagram has a decomposed diagram, which is unique up to a unique biholomorphism over
the surface.  The projection is one to one over the outside and two to one over the interior of the
region, it carries the circles one to one, and the crossings of the new diagram are those outside
the region.  A part of the region that reaches the ends of the surface has edges of both kinds.  The
surface diagrams of the source are the regions that meet the boundary of the surface in their
vertices alone, where edges of the two kinds meet, such as the bigon in the disc.  The strip in the
plane, with one circle about each edge, gives two discs with one circle each. -/

namespace FurtherNotions.DecomposedDiagramSanity

open scoped Manifold ContDiff Topology NNReal
open Set Sutured

noncomputable section

variable {S S' S'' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [TopologicalSpace S'']
  [ChartedSpace ℂ S''] [RiemannSurface S''] {ι ι' ι'' : Type*}
  {α β : ι → Set S} {α' β' : ι' → Set S'} {α'' β'' : ι'' → Set S''}

/-! ### Fibres of the projection -/

/-- The edges lie in the region. -/
theorem edges_subset (Q : DecomposedDiagram α β α' β') : Q.edgeA ∪ Q.edgeB ⊆ Q.region := by
  rw [← Q.frontier_region]
  exact Q.isSubsurface.1.frontier_subset

/-- Over the outside there is one point. -/
theorem existsUnique_of_notMem (Q : DecomposedDiagram α β α' β') {q : S} (hq : q ∉ Q.region) :
    ∃! z, Q.proj z = q := by
  obtain ⟨z, hz, rfl⟩ := Q.bijOn_outside.surjOn hq
  exact ⟨z, rfl, fun w hw => Q.bijOn_outside.injOn (by simpa [hw] using hz) hz hw⟩

/-- Over a point of the region off the edges there are two points, one in each copy. -/
theorem fibre_eq (Q : DecomposedDiagram α β α' β') {q : S} (hq : q ∈ interior Q.region) :
    ∃ z ∈ Q.copyA, ∃ w ∈ Q.copyB, z ≠ w ∧ Q.proj ⁻¹' {q} = {z, w} := by
  have hf : q ∉ Q.edgeA ∪ Q.edgeB := by
    rw [← Q.frontier_region]
    exact fun h => h.2 hq
  obtain ⟨z, hz, hzq⟩ := Q.bijOn_copyA.surjOn ⟨interior_subset hq, fun h => hf (Or.inr h)⟩
  obtain ⟨w, hw, hwq⟩ := Q.bijOn_copyB.surjOn ⟨interior_subset hq, fun h => hf (Or.inl h)⟩
  refine ⟨z, hz, w, hw, fun h => Set.disjoint_left.1 Q.disjoint_copies hz (h ▸ hw), ?_⟩
  ext v
  constructor
  · intro hv
    have hv' : v ∈ Q.copyA ∪ Q.copyB := by
      rw [← Q.preimage_region, mem_preimage, show Q.proj v = q from hv]
      exact interior_subset hq
    rcases hv' with h | h
    · exact Or.inl (Q.bijOn_copyA.injOn h hz (hv.trans hzq.symm))
    · exact Or.inr (Q.bijOn_copyB.injOn h hw (hv.trans hwq.symm))
  · rintro (rfl | rfl)
    exacts [hzq, hwq]

/-- Over an edge of the first kind there is one point, in the first copy. -/
theorem existsUnique_of_mem_edgeA (Q : DecomposedDiagram α β α' β') {q : S} (hq : q ∈ Q.edgeA) :
    (∃! z, Q.proj z = q) ∧ ∃ z ∈ Q.copyA, Q.proj z = q := by
  obtain ⟨z, hz, hzq⟩ := Q.bijOn_copyA.surjOn ⟨edges_subset Q (Or.inl hq),
    Set.disjoint_left.1 Q.disjoint_edges hq⟩
  refine ⟨⟨z, hzq, fun w hw => ?_⟩, z, hz, hzq⟩
  have hw' : w ∈ Q.copyA ∪ Q.copyB := by
    rw [← Q.preimage_region, mem_preimage, show Q.proj w = q from hw]
    exact edges_subset Q (Or.inl hq)
  rcases hw' with h | h
  · exact Q.bijOn_copyA.injOn h hz (hw.trans hzq.symm)
  · exact absurd (by rwa [← hw] at hq) (Q.bijOn_copyB.mapsTo h).2

/-- The boundary of each copy in the new surface lies over the edges that it keeps, and covers
them. -/
theorem image_frontier_copies (Q : DecomposedDiagram α β α' β') :
    Q.proj '' frontier Q.copyA = Q.edgeA ∧ Q.proj '' frontier Q.copyB = Q.edgeB := by
  have hp := Q.isLocalDiffeomorph.isLocalHomeomorph
  have key : ∀ {K L : Set S'} {A B : Set S}, IsClosed K → IsClosed L → Disjoint K L →
      Q.proj ⁻¹' Q.region = K ∪ L → frontier Q.region = A ∪ B → Disjoint A B →
      BijOn Q.proj K (Q.region \ B) → Q.proj '' frontier K = A := by
    intro K L A B hK hL hKL hr hf hAB hb
    rw [hK.frontier_eq]
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
      have h : Q.proj z ∈ frontier Q.region := by
        rw [Q.isSubsurface.1.frontier_eq]
        refine ⟨(hb.mapsTo hz).1, fun hi => hzi (mem_interior_iff_mem_nhds.2 ?_)⟩
        filter_upwards [hp.continuous.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hi),
          hL.isOpen_compl.mem_nhds (Set.disjoint_left.1 hKL hz)] with v hv hv'
        have h : v ∈ K ∪ L := hr ▸ (interior_subset hv : Q.proj v ∈ Q.region)
        exact h.resolve_right hv'
      rw [hf] at h
      exact h.resolve_right (hb.mapsTo hz).2
    · have hq' : q ∈ frontier Q.region := hf ▸ Or.inl hq
      rw [Q.isSubsurface.1.frontier_eq] at hq'
      obtain ⟨z, hz, rfl⟩ := hb.surjOn ⟨hq'.1, Set.disjoint_left.1 hAB hq⟩
      refine ⟨z, ⟨hz, fun hi => hq'.2 (mem_interior.2 ⟨Q.proj '' interior K, ?_,
        hp.isOpenMap _ isOpen_interior, mem_image_of_mem _ hi⟩)⟩, rfl⟩
      exact (image_mono interior_subset).trans (hb.image_eq.subset.trans sdiff_subset)
  exact ⟨key Q.isClosed_copies.1 Q.isClosed_copies.2 Q.disjoint_copies Q.preimage_region
    Q.frontier_region Q.disjoint_edges Q.bijOn_copyA, key Q.isClosed_copies.2 Q.isClosed_copies.1
    Q.disjoint_copies.symm (Q.preimage_region.trans (union_comm _ _))
    (Q.frontier_region.trans (union_comm _ _)) Q.disjoint_edges.symm Q.bijOn_copyB⟩

/-- The projection is not one to one when the region has interior. -/
theorem not_injective (Q : DecomposedDiagram α β α' β') (h : (interior Q.region).Nonempty) :
    ¬ Function.Injective Q.proj := fun hinj => by
  obtain ⟨q, hq⟩ := h
  obtain ⟨z, -, w, -, hne, he⟩ := fibre_eq Q hq
  have hz : z ∈ Q.proj ⁻¹' {q} := he ▸ Or.inl rfl
  have hw : w ∈ Q.proj ⁻¹' {q} := he ▸ Or.inr rfl
  exact hne (hinj (hz.trans hw.symm))

/-! ### The region -/

/-- The region is the closure of its interior. -/
theorem closure_interior_region (Q : DecomposedDiagram α β α' β') :
    closure (interior Q.region) = Q.region := by
  obtain ⟨hc, hs⟩ := Q.isSubsurface
  refine (hc.closure_interior_subset).antisymm fun q hq => ?_
  by_contra hn
  obtain ⟨φ, hφ, hd, he⟩ := hs q ⟨subset_closure hq, fun h => hn (subset_closure h)⟩
  refine hd ?_
  have hq0 : 0 ≤ φ q := he.self_of_nhds.1 hq
  have hle : ∀ᶠ x in 𝓝 q, φ x ≤ 0 := by
    have hev : ∀ᶠ x in 𝓝 q, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) 1 φ x :=
      (contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hφ.of_le (by simp))
    filter_upwards [he.eventually_nhds, hev, isClosed_closure.isOpen_compl.mem_nhds hn]
      with x hx hφx hxn
    by_contra h
    refine hxn (subset_closure (mem_interior_iff_mem_nhds.2 ?_))
    filter_upwards [hx, hφx.continuousAt.eventually (lt_mem_nhds (not_le.1 h))] with y hy hy'
    exact hy.2 hy'.le
  have hmax : IsLocalMax (φ ∘ (extChartAt 𝓘(ℝ, ℂ) q).symm) (extChartAt 𝓘(ℝ, ℂ) q q) := by
    have hc : Filter.Tendsto (extChartAt 𝓘(ℝ, ℂ) q).symm (𝓝 (extChartAt 𝓘(ℝ, ℂ) q q)) (𝓝 q) := by
      simpa using (continuousAt_extChartAt_symm (I := 𝓘(ℝ, ℂ)) q).tendsto
    exact (hc.eventually hle).mono fun x hx => hx.trans (by
      rwa [Function.comp_apply, extChartAt_to_inv])
  have h0 := hmax.fderiv_eq_zero
  rw [← fderivWithin_univ, ← ModelWithCorners.range_eq_univ 𝓘(ℝ, ℂ)] at h0
  exact (hφ.mdifferentiableAt (by simp)).mfderiv.trans h0

/-- **The vertices.**  A closed part of the region that the edges of one kind miss has no vertex, so
it is compact. -/
theorem isCompact_of_disjoint (Q : DecomposedDiagram α β α' β') {K : Set S} (hK : IsClosed K)
    (hK' : IsClosed (Q.region \ K)) (hKP : K ⊆ Q.region)
    (h : Disjoint K Q.edgeA ∨ Disjoint K Q.edgeB) : IsCompact K := by
  obtain ⟨V, -, hV, hc⟩ := Q.hasCorners
  refine hc.of_isClosed_subset hK fun x hx => subset_closure ⟨hKP hx, fun hxV => ?_⟩
  obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hxV
  obtain ⟨hcl, hr, hA, hB⟩ := hV v hv
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_range hcl.continuous) K _ hK
    hK' (hr.trans (union_sdiff_cancel hKP).superset) (by simp) with h' | h'
  · rcases h with h | h
    · exact Set.disjoint_left.1 h (h' (mem_range_self (0, 0))) (hA.superset rfl)
    · exact Set.disjoint_left.1 h (h' (mem_range_self (1, 0))) (hB.superset rfl)
  · exact (h' hxv).2 hx

/-! ### The curves -/

/-- The lower curves avoid the second copy and are carried one to one onto the old ones. -/
theorem bijOn_lower (Q : DecomposedDiagram α β α' β') :
    Disjoint (⋃ i, α' i) Q.copyB ∧ BijOn Q.proj (⋃ i, α' i) (⋃ i, α i) := by
  have h : (⋃ i, α' i) = Q.proj ⁻¹' (⋃ i, α i) \ Q.copyB := by
    rw [← sUnion_range, Q.range_lower, sUnion_range, preimage_iUnion, iUnion_sdiff]
  rw [h]
  refine ⟨disjoint_sdiff_left, fun z hz => hz.1, fun z hz w hw hzw => ?_, fun q hq => ?_⟩
  · by_cases hr : Q.proj z ∈ Q.region
    · have hz' : z ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ hr
      have hw' : w ∈ Q.copyA ∪ Q.copyB :=
        Q.preimage_region ▸ (show Q.proj w ∈ Q.region from hzw ▸ hr)
      exact Q.bijOn_copyA.injOn (hz'.resolve_right hz.2) (hw'.resolve_right hw.2) hzw
    · exact (existsUnique_of_notMem Q hr).unique rfl hzw.symm
  · have hB : q ∉ Q.edgeB := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact Set.disjoint_left.1 (Q.disjoint_lower i) hi
    by_cases hr : q ∈ Q.region
    · obtain ⟨z, hz, rfl⟩ := Q.bijOn_copyA.surjOn ⟨hr, hB⟩
      exact ⟨z, ⟨hq, Set.disjoint_left.1 Q.disjoint_copies hz⟩, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := Q.bijOn_outside.surjOn hr
      exact ⟨z, ⟨hq, fun h => hz (Q.preimage_region ▸ Or.inr h)⟩, rfl⟩

/-- The upper curves avoid the first copy and are carried one to one onto the old ones. -/
theorem bijOn_upper (Q : DecomposedDiagram α β α' β') :
    Disjoint (⋃ i, β' i) Q.copyA ∧ BijOn Q.proj (⋃ i, β' i) (⋃ i, β i) := by
  have h : (⋃ i, β' i) = Q.proj ⁻¹' (⋃ i, β i) \ Q.copyA := by
    rw [← sUnion_range, Q.range_upper, sUnion_range, preimage_iUnion, iUnion_sdiff]
  rw [h]
  refine ⟨disjoint_sdiff_left, fun z hz => hz.1, fun z hz w hw hzw => ?_, fun q hq => ?_⟩
  · by_cases hr : Q.proj z ∈ Q.region
    · have hz' : z ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ hr
      have hw' : w ∈ Q.copyA ∪ Q.copyB :=
        Q.preimage_region ▸ (show Q.proj w ∈ Q.region from hzw ▸ hr)
      exact Q.bijOn_copyB.injOn (hz'.resolve_left hz.2) (hw'.resolve_left hw.2) hzw
    · exact (existsUnique_of_notMem Q hr).unique rfl hzw.symm
  · have hA : q ∉ Q.edgeA := by
      obtain ⟨i, hi⟩ := mem_iUnion.1 hq
      exact Set.disjoint_left.1 (Q.disjoint_upper i) hi
    by_cases hr : q ∈ Q.region
    · obtain ⟨z, hz, rfl⟩ := Q.bijOn_copyB.surjOn ⟨hr, hA⟩
      exact ⟨z, ⟨hq, fun h => Set.disjoint_left.1 Q.disjoint_copies h hz⟩, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := Q.bijOn_outside.surjOn hr
      exact ⟨z, ⟨hq, fun h => hz (Q.preimage_region ▸ Or.inl h)⟩, rfl⟩

/-- **The crossings** of the decomposed diagram are those of the diagram outside the region. -/
theorem bijOn_crossings (Q : DecomposedDiagram α β α' β') :
    BijOn Q.proj ((⋃ i, α' i) ∩ ⋃ i, β' i) (((⋃ i, α i) ∩ ⋃ i, β i) \ Q.region) := by
  obtain ⟨hαB, hα⟩ := bijOn_lower Q
  obtain ⟨hβA, hβ⟩ := bijOn_upper Q
  refine ⟨fun z hz => ⟨⟨hα.mapsTo hz.1, hβ.mapsTo hz.2⟩, fun hr => ?_⟩,
    hα.injOn.mono inter_subset_left, fun q hq => ?_⟩
  · have hz' : z ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ hr
    exact hz'.elim (Set.disjoint_left.1 hβA hz.2) (Set.disjoint_left.1 hαB hz.1)
  · obtain ⟨z, hz, hzq⟩ := hα.surjOn hq.1.1
    obtain ⟨w, hw, hwq⟩ := hβ.surjOn hq.1.2
    have : z = w := (existsUnique_of_notMem Q hq.2).unique hzq hwq
    exact ⟨z, ⟨hz, this ▸ hw⟩, hzq⟩

/-- Off the second copy the surface is the old one without the second edges. -/
theorem bijOn_compl_copyB (Q : DecomposedDiagram α β α' β') : BijOn Q.proj Q.copyBᶜ Q.edgeBᶜ := by
  refine ⟨fun z hz hB => ?_, fun z hz w hw h => ?_, fun q hq => ?_⟩
  · have hz' : z ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ edges_subset Q (Or.inr hB)
    exact (Q.bijOn_copyA.mapsTo (hz'.resolve_right hz)).2 hB
  · by_cases hr : Q.proj z ∈ Q.region
    · have hz' : z ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ hr
      have hw' : w ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ (show Q.proj w ∈ Q.region from h ▸ hr)
      exact Q.bijOn_copyA.injOn (hz'.resolve_right hz) (hw'.resolve_right hw) h
    · exact (existsUnique_of_notMem Q hr).unique rfl h.symm
  · by_cases hr : q ∈ Q.region
    · obtain ⟨z, hz, rfl⟩ := Q.bijOn_copyA.surjOn ⟨hr, hq⟩
      exact ⟨z, Set.disjoint_left.1 Q.disjoint_copies hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := Q.bijOn_outside.surjOn hr
      exact ⟨z, fun h => hz (Q.preimage_region ▸ Or.inr h), rfl⟩

/-- **The lower curves stay whole**: compact curves have a compact lift. -/
theorem isCompact_lower (Q : DecomposedDiagram α β α' β') (h : IsCompact (⋃ i, α i)) :
    IsCompact (⋃ i, α' i) := by
  have hp := Q.isLocalDiffeomorph.isLocalHomeomorph
  have hb := bijOn_compl_copyB Q
  have ho : IsOpen Q.copyBᶜ := Q.isClosed_copies.2.isOpen_compl
  have hf : Topology.IsOpenEmbedding (Q.proj ∘ (Subtype.val : ↥Q.copyBᶜ → S')) :=
    .of_continuous_injective_isOpenMap (hp.continuous.comp continuous_subtype_val)
      hb.injOn.injective (hp.isOpenMap.comp ho.isOpenMap_subtype_val)
  have hsub : (⋃ i, α i) ⊆ range (Q.proj ∘ (Subtype.val : ↥Q.copyBᶜ → S')) := fun q hq => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨z, hz, hzq⟩ := hb.surjOn (Set.disjoint_left.1 (Q.disjoint_lower i) hi)
    exact ⟨⟨z, hz⟩, hzq⟩
  have h' := ((hf.isInducing.isCompact_preimage_iff hsub).2 h).image continuous_subtype_val
  rwa [preimage_comp, Subtype.image_preimage_val, inter_comm, ← sdiff_eq, preimage_iUnion,
    iUnion_sdiff, ← sUnion_range, ← Q.range_lower, sUnion_range] at h'

/-! ### Existence and uniqueness -/

/-- The point `w` of the second surface corresponds to the point `z` of the first: both lie over one
point, and in the same copies. -/
def Corresponds (Q : DecomposedDiagram α β α' β') (Q₂ : DecomposedDiagram α β α'' β'') (z : S')
    (w : S'') : Prop :=
  Q₂.proj w = Q.proj z ∧ (w ∈ Q₂.copyA ↔ z ∈ Q.copyA) ∧ (w ∈ Q₂.copyB ↔ z ∈ Q.copyB)

/-- Two diagrams of one region with the same edges have corresponding points. -/
theorem existsUnique_corresponds (Q : DecomposedDiagram α β α' β')
    (Q₂ : DecomposedDiagram α β α'' β'') (hP : Q₂.region = Q.region) (hA : Q₂.edgeA = Q.edgeA)
    (hB : Q₂.edgeB = Q.edgeB) (z : S') : ∃! w, Corresponds Q Q₂ z w := by
  have hAB : ∀ {v}, v ∈ Q.copyA → v ∉ Q.copyB := fun h => Set.disjoint_left.1 Q.disjoint_copies h
  have hAB₂ : ∀ {v}, v ∈ Q₂.copyA → v ∉ Q₂.copyB := fun h =>
    Set.disjoint_left.1 Q₂.disjoint_copies h
  by_cases hr : Q.proj z ∈ Q.region
  · have hz : z ∈ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ hr
    rcases hz with h | h
    · obtain ⟨w, hw, hwz⟩ := Q₂.bijOn_copyA.surjOn (by
        rw [hP, hB]; exact Q.bijOn_copyA.mapsTo h)
      refine ⟨w, ⟨hwz, iff_of_true hw h, iff_of_false (hAB₂ hw) (hAB h)⟩, fun v hv => ?_⟩
      exact Q₂.bijOn_copyA.injOn (hv.2.1.2 h) hw (hv.1.trans hwz.symm)
    · have h' : z ∉ Q.copyA := fun ha => hAB ha h
      obtain ⟨w, hw, hwz⟩ := Q₂.bijOn_copyB.surjOn (by
        rw [hP, hA]; exact Q.bijOn_copyB.mapsTo h)
      refine ⟨w, ⟨hwz, iff_of_false (fun ha => hAB₂ ha hw) h', iff_of_true hw h⟩, fun v hv => ?_⟩
      exact Q₂.bijOn_copyB.injOn (hv.2.2.2 h) hw (hv.1.trans hwz.symm)
  · have hz : z ∉ Q.copyA ∪ Q.copyB := Q.preimage_region ▸ hr
    obtain ⟨w, hwz, hu⟩ := existsUnique_of_notMem Q₂ (q := Q.proj z) (hP ▸ hr)
    have hw : w ∉ Q₂.copyA ∪ Q₂.copyB := by
      rw [← Q₂.preimage_region, mem_preimage, show Q₂.proj w = Q.proj z from hwz, hP]
      exact hr
    exact ⟨w, ⟨hwz, iff_of_false (fun h => hw (Or.inl h)) fun h => hz (Or.inl h),
      iff_of_false (fun h => hw (Or.inr h)) fun h => hz (Or.inr h)⟩, fun v hv => hu v hv.1⟩

/-- Corresponding points depend continuously on each other. -/
theorem continuous_of_corresponds (Q : DecomposedDiagram α β α' β')
    (Q₂ : DecomposedDiagram α β α'' β'') (hP : Q₂.region = Q.region) (hA : Q₂.edgeA = Q.edgeA)
    (hB : Q₂.edgeB = Q.edgeB) {f : S' → S''} (hf : ∀ z, Corresponds Q Q₂ z (f z)) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨h, hz, hh⟩ := Q₂.isLocalDiffeomorph.isLocalHomeomorph (f z)
  have hp : ContinuousAt Q.proj z :=
    Q.isLocalDiffeomorph.isLocalHomeomorph.continuous.continuousAt
  have hpz : Q.proj z = h (f z) := by rw [← hh, (hf z).1]
  have ht : Q.proj z ∈ h.target := hpz ▸ h.map_source hz
  have hsz : h.symm (Q.proj z) = f z := by rw [hpz, h.left_inv hz]
  have hc : ContinuousAt (h.symm ∘ Q.proj) z := (h.continuousAt_symm ht).comp hp
  refine hc.congr ?_
  -- the local section stays in the copy that contains the point
  have hover : ∀ᶠ v in 𝓝 z, Q₂.proj ((h.symm ∘ Q.proj) v) = Q.proj v := by
    filter_upwards [hp.preimage_mem_nhds (h.open_target.mem_nhds ht)] with v hv
    rw [hh]
    exact h.right_inv hv
  have haway : ∀ {K : Set S'} {K₂ : Set S''}, IsClosed K → IsClosed K₂ → z ∉ K → f z ∉ K₂ →
      ∀ᶠ v in 𝓝 z, v ∉ K ∧ (h.symm ∘ Q.proj) v ∉ K₂ := fun {K K₂} hK hK₂ h₁ h₂ =>
    Filter.inter_mem (hK.isOpen_compl.mem_nhds h₁) (hc.preimage_mem_nhds
      (hK₂.isOpen_compl.mem_nhds (by rw [Function.comp_apply, hsz]; exact h₂)))
  have hAB : z ∉ Q.copyA ∨ z ∉ Q.copyB :=
    or_iff_not_imp_left.2 fun h₁ => Set.disjoint_left.1 Q.disjoint_copies (not_not.1 h₁)
  have key : ∀ᶠ v in 𝓝 z, Corresponds Q Q₂ v ((h.symm ∘ Q.proj) v) := by
    have hr : ∀ v, Q₂.proj ((h.symm ∘ Q.proj) v) = Q.proj v →
        ((h.symm ∘ Q.proj) v ∈ Q₂.copyA ∪ Q₂.copyB ↔ v ∈ Q.copyA ∪ Q.copyB) := fun v hv => by
      rw [← Q.preimage_region, ← Q₂.preimage_region, mem_preimage, mem_preimage, hv, hP]
    rcases hAB with h₁ | h₁
    · filter_upwards [hover, haway Q.isClosed_copies.1 Q₂.isClosed_copies.1 h₁
        fun h' => h₁ ((hf z).2.1.1 h')] with v hv ⟨hv₁, hv₂⟩
      have := hr v hv
      rw [mem_union, mem_union, or_iff_right hv₁, or_iff_right hv₂] at this
      exact ⟨hv, iff_of_false hv₂ hv₁, this⟩
    · filter_upwards [hover, haway Q.isClosed_copies.2 Q₂.isClosed_copies.2 h₁
        fun h' => h₁ ((hf z).2.2.1 h')] with v hv ⟨hv₁, hv₂⟩
      have := hr v hv
      rw [mem_union, mem_union, or_iff_left hv₁, or_iff_left hv₂] at this
      exact ⟨hv, this, iff_of_false hv₂ hv₁⟩
  filter_upwards [key] with v hv
  exact (existsUnique_corresponds Q Q₂ hP hA hB v).unique hv (hf v)

/-- A continuous map over the surface is holomorphic, as the projections are local
biholomorphisms. -/
theorem contMDiff_of_proj_comp_eq (Q : DecomposedDiagram α β α' β')
    (Q₂ : DecomposedDiagram α β α'' β'') {f : S' → S''} (hf : Continuous f)
    (h : Q₂.proj ∘ f = Q.proj) : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := fun z => by
  have hl := Q₂.isLocalDiffeomorph (f z)
  have hp : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (Q₂.proj ∘ f) z := h ▸ Q.isLocalDiffeomorph.contMDiff z
  refine (hl.localInverse_contMDiffAt.comp z hp).congr_of_eventuallyEq ?_
  filter_upwards [hf.continuousAt.eventually hl.localInverse_eventuallyEq_left] with v hv
  exact hv.symm

/-- **Uniqueness.**  Two decomposed diagrams of one region with the same edges are identified by a
biholomorphism over the surface, which carries the copies and the curves to each other. -/
theorem exists_diffeomorph (Q : DecomposedDiagram α β α' β') (Q₂ : DecomposedDiagram α β α'' β'')
    (hP : Q₂.region = Q.region) (hA : Q₂.edgeA = Q.edgeA) (hB : Q₂.edgeB = Q.edgeB) :
    ∃ e : S' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'', Q₂.proj ∘ e = Q.proj ∧ e ⁻¹' Q₂.copyA = Q.copyA ∧
      e ⁻¹' Q₂.copyB = Q.copyB ∧ (range α' = range fun i => e ⁻¹' α'' i) ∧
      range β' = range fun i => e ⁻¹' β'' i := by
  choose f hf hfu using existsUnique_corresponds Q Q₂ hP hA hB
  choose g hg hgu using existsUnique_corresponds Q₂ Q hP.symm hA.symm hB.symm
  have hsymm : ∀ {z w}, Corresponds Q Q₂ z w → Corresponds Q₂ Q w z := fun h =>
    ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  have hsymm' : ∀ {z w}, Corresponds Q₂ Q w z → Corresponds Q Q₂ z w := fun h =>
    ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  let e : S' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S'' :=
    { toFun := f
      invFun := g
      left_inv := fun z => (hgu (f z) z (hsymm (hf z))).symm
      right_inv := fun w => (hfu (g w) w (hsymm' (hg w))).symm
      contMDiff_toFun := contMDiff_of_proj_comp_eq Q Q₂
        (continuous_of_corresponds Q Q₂ hP hA hB hf) (funext fun z => (hf z).1)
      contMDiff_invFun := contMDiff_of_proj_comp_eq Q₂ Q
        (continuous_of_corresponds Q₂ Q hP.symm hA.symm hB.symm hg) (funext fun w => (hg w).1) }
  have heA : e ⁻¹' Q₂.copyA = Q.copyA := Set.ext fun z => (hf z).2.1
  have heB : e ⁻¹' Q₂.copyB = Q.copyB := Set.ext fun z => (hf z).2.2
  have hep : Q₂.proj ∘ e = Q.proj := funext fun z => (hf z).1
  refine ⟨e, hep, heA, heB, ?_, ?_⟩
  · have h : (range fun i => e ⁻¹' α'' i) = preimage e '' range α'' := range_comp (preimage e) α''
    rw [h, Q₂.range_lower, Q.range_lower, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    rw [Function.comp_apply, preimage_sdiff, heB, ← preimage_comp, hep]
  · have h : (range fun i => e ⁻¹' β'' i) = preimage e '' range β'' := range_comp (preimage e) β''
    rw [h, Q₂.range_upper, Q.range_upper, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    rw [Function.comp_apply, preimage_sdiff, heA, ← preimage_comp, hep]

/-- **Existence.**  A region that is not everything, with its boundary in two disjoint closed parts
that meet at every vertex, of which the upper curves miss the first and the lower ones the second,
has a decomposed diagram. -/
theorem exists_decomposedDiagram {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {α β : ι → Set S} {P A B : Set S} (hP : IsSubsurface P)
    (hne : Pᶜ.Nonempty) (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hf : frontier P = A ∪ B) (hc : HasCorners P A B) (hα : ∀ i, Disjoint (α i) B)
    (hβ : ∀ i, Disjoint (β i) A) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace ℂ S') (_ : RiemannSurface S')
      (α' β' : ι → Set S') (Q : DecomposedDiagram α β α' β'),
      Q.region = P ∧ Q.edgeA = A ∧ Q.edgeB = B := by
  have hsub : A ∪ B ⊆ P := hf ▸ hP.1.frontier_subset
  let C : SurfaceCut S :=
    { region := P
      edgeA := A
      edgeB := B
      isClosed_region := hP.1
      isClosed_edgeA := hA
      isClosed_edgeB := hB
      edgeA_subset := subset_union_left.trans hsub
      edgeB_subset := subset_union_right.trans hsub
      disjoint_edges := hAB
      frontier_subset := hf.subset
      nonempty_outside := hne }
  exact ⟨C.Decomposed, inferInstance, inferInstance, inferInstance, _, _,
    DecomposedDiagram.ofCut C hP hf hc hα hβ (Homeomorph.refl _) C.isLocalDiffeomorph_proj rfl rfl,
    rfl, rfl, rfl⟩

/-! ### Vertices -/

/-- The point `x` is a vertex of `P` at which an edge in `A` meets one in `B`: near it the region is
a triangle with the vertex `x`, one side in `A`, the next in `B` and no other point of them. -/
def IsCorner {X : Type*} [TopologicalSpace X] (P A B : Set X) (x : X) : Prop :=
  ∃ e : unitInterval × unitInterval → X, Continuous e ∧ range e ⊆ P ∧ range e ∈ 𝓝[P] x ∧
    e ⁻¹' {x} = {p | p.2 = 0} ∧ InjOn e {p | p.2 ≠ 0} ∧
    e ⁻¹' A = {p | p.1 = 0 ∨ p.2 = 0} ∧ e ⁻¹' B = {p | p.1 = 1 ∨ p.2 = 0}

/-- The heights of the half strip near a vertex. -/
def depth (t : ℝ≥0) : unitInterval :=
  ⟨(1 + (t : ℝ))⁻¹, by positivity, inv_le_one_of_one_le₀ (le_add_of_nonneg_right t.2)⟩

theorem depth_ne_zero (t : ℝ≥0) : depth t ≠ 0 := fun h =>
  (inv_pos.2 (by positivity : (0 : ℝ) < 1 + t)).ne' (congrArg Subtype.val h)

theorem depth_injective : Function.Injective depth := fun t t' h => by
  have h' := inv_injective (congrArg Subtype.val h : (1 + (t : ℝ))⁻¹ = (1 + (t' : ℝ))⁻¹)
  exact NNReal.coe_injective (add_left_cancel h')

theorem continuous_depth : Continuous depth :=
  .subtype_mk (Continuous.inv₀ (by fun_prop) fun t => by positivity) _

theorem tendsto_depth : Filter.Tendsto depth Filter.atTop (𝓝 0) := by
  refine tendsto_subtype_rng.2 (tendsto_inv_atTop_zero.comp ?_)
  exact Filter.tendsto_atTop_add_const_left _ _ (NNReal.tendsto_coe_atTop.2 Filter.tendsto_id)

theorem exists_depth_eq {s : unitInterval} (hs : s ≠ 0) : ∃ t, depth t = s := by
  have h0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
  refine ⟨⟨(s : ℝ)⁻¹ - 1, sub_nonneg.2 ((one_le_inv₀ h0).2 s.2.2)⟩, Subtype.ext ?_⟩
  show (1 + ((s : ℝ)⁻¹ - 1))⁻¹ = s
  rw [add_sub_cancel, inv_inv]

/-- Inside the surface a quasi-polygon with its vertices on the boundary has corners. -/
theorem hasCorners_of_isCorner {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {i : S → X} (hi : Topology.IsOpenEmbedding i) {P A B : Set X} (hP : IsClosed P)
    (hv : P \ range i = A ∩ B) (hn : (A ∩ B).Finite) (hc : ∀ x ∈ A ∩ B, IsCorner P A B x) :
    HasCorners (i ⁻¹' P) (i ⁻¹' A) (i ⁻¹' B) := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  choose e hec heP hen hex hei heA heB using fun x : ↥(A ∩ B) => hc x x.2
  have hr : ∀ (x : ↥(A ∩ B)) (p : unitInterval × ℝ≥0), e x (p.1, depth p.2) ∈ range i := by
    intro x p
    by_contra h
    have h' : e x (p.1, depth p.2) ∈ A ∩ B := hv ▸ ⟨heP x (mem_range_self _), h⟩
    have hA := ((heA x).subset h'.1).resolve_right (depth_ne_zero _)
    have hB := ((heB x).subset h'.2).resolve_right (depth_ne_zero _)
    exact zero_ne_one (hA.symm.trans hB)
  choose v hiv using hr
  have hcl : ∀ x, Topology.IsClosedEmbedding (v x) := fun x => by
    have hcont : Continuous (v x) := hi.isInducing.continuous_iff.2 <| by
      rw [show i ∘ v x = fun p => e x (p.1, depth p.2) from funext (hiv x)]
      exact (hec x).comp (continuous_fst.prodMk (continuous_depth.comp continuous_snd))
    have hinj : Function.Injective (v x) := fun p p' h => by
      have h' := hei x (depth_ne_zero p.2) (depth_ne_zero p'.2)
        ((hiv x p).symm.trans ((congrArg i h).trans (hiv x p')))
      exact Prod.ext (congrArg Prod.fst h' :) (depth_injective (congrArg Prod.snd h' :))
    refine .of_continuous_injective_isClosedMap hcont hinj (isProperMap_iff_tendsto_cocompact.2
      ⟨hcont, fun U hU => ?_⟩).isClosedMap
    obtain ⟨K, hK, hKU⟩ := Filter.mem_cocompact.1 hU
    -- the image of a compact set stays away from the vertex
    have hC : IsCompact (Prod.snd '' (e x ⁻¹' (i '' K))) :=
      (((hK.image hi.continuous).isClosed.preimage (hec x)).isCompact).image continuous_snd
    have h0 : (0 : unitInterval) ∉ Prod.snd '' (e x ⁻¹' (i '' K)) := by
      rintro ⟨p, ⟨y, -, hy⟩, hp⟩
      exact (hv.superset x.2).2 ⟨y, hy.trans ((hex x).superset hp)⟩
    obtain ⟨T, hT⟩ := Filter.eventually_atTop.1
      (tendsto_depth.eventually (hC.isClosed.isOpen_compl.mem_nhds h0))
    refine Filter.mem_cocompact.2 ⟨univ ×ˢ Icc 0 T, isCompact_univ.prod isCompact_Icc, fun p hp =>
      hKU fun hpK => hT p.2 (not_lt.1 fun h => hp ⟨mem_univ _, zero_le, h.le⟩) ?_⟩
    exact ⟨(p.1, depth p.2), ⟨v x p, hpK, hiv x p⟩, rfl⟩
  have := hn.to_subtype
  refine ⟨range v, finite_range v, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨hcl x, ?_, ?_, ?_⟩
    · rintro _ ⟨p, rfl⟩
      rw [mem_preimage, hiv x]
      exact heP x (mem_range_self _)
    · ext p
      rw [mem_preimage, mem_preimage, hiv x]
      exact (Set.ext_iff.1 (heA x) _).trans (or_iff_left (depth_ne_zero _))
    · ext p
      rw [mem_preimage, mem_preimage, hiv x]
      exact (Set.ext_iff.1 (heB x) _).trans (or_iff_left (depth_ne_zero _))
  · choose U hU using fun x => mem_nhdsWithin.1 (hen x)
    have hZ : IsCompact (P \ ⋃ x, U x) := (hP.sdiff (isOpen_iUnion fun x => (hU x).1)).isCompact
    have hZi : P \ ⋃ x, U x ⊆ range i := fun y hy => by
      by_contra h
      exact hy.2 (mem_iUnion.2 ⟨⟨y, hv ▸ ⟨hy.1, h⟩⟩, (hU _).2.1⟩)
    refine ((hi.isInducing.isCompact_preimage_iff hZi).2 hZ).closure_of_subset ?_
    rintro y ⟨hy, hyV⟩
    refine ⟨hy, fun h => ?_⟩
    obtain ⟨x, hyx⟩ := mem_iUnion.1 h
    obtain ⟨p, hp⟩ := (hU x).2.2 ⟨hyx, hy⟩
    have hp0 : p.2 ≠ 0 := fun h0 => (hv.superset x.2).2 ⟨y, hp.symm.trans ((hex x).superset h0)⟩
    obtain ⟨t, ht⟩ := exists_depth_eq hp0
    refine hyV (mem_iUnion₂.2 ⟨v x, mem_range_self x, (p.1, t), hi.injective ?_⟩)
    rw [hiv x, ht]
    exact hp

/-- The point of the half strip at a depth. -/
def ofDepth (s : unitInterval) : ℝ≥0 := ((s : ℝ)⁻¹ - 1).toNNReal

theorem depth_ofDepth {s : unitInterval} (hs : s ≠ 0) : depth (ofDepth s) = s := by
  have h0 : (0 : ℝ) < s := lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)
  refine Subtype.ext ?_
  show (1 + ((((s : ℝ)⁻¹ - 1).toNNReal : ℝ≥0) : ℝ))⁻¹ = s
  rw [Real.coe_toNNReal _ (sub_nonneg.2 ((one_le_inv₀ h0).2 s.2.2)), add_sub_cancel, inv_inv]

theorem tendsto_ofDepth : Filter.Tendsto ofDepth (𝓝[≠] 0) Filter.atTop := by
  refine tendsto_real_toNNReal_atTop.comp (Filter.tendsto_atTop_add_const_right _ _ ?_)
  refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2
    ⟨(continuous_subtype_val.tendsto' (0 : unitInterval) 0 rfl).mono_left nhdsWithin_le_nhds, ?_⟩)
  exact eventually_nhdsWithin_of_forall fun s hs =>
    lt_of_le_of_ne s.2.1 fun h => hs (Subtype.ext h.symm)

/-- A half strip that ends at a point, with this point. -/
def triangle {Y X : Type*} (i : Y → X) (v : unitInterval × ℝ≥0 → Y) (x : X)
    (p : unitInterval × unitInterval) : X :=
  open Classical in if p.2 = 0 then x else i (v (p.1, ofDepth p.2))

theorem continuous_triangle {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] {i : Y → X}
    (hi : Continuous i) {v : unitInterval × ℝ≥0 → Y} (hv : Continuous v) {x : X}
    (hx : Filter.Tendsto (i ∘ v) (Filter.comap Prod.snd Filter.atTop) (𝓝 x)) :
    Continuous (triangle i v x) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : p.2 = 0
  · have h0 : triangle i v x p = x := if_pos hp
    rw [ContinuousAt, h0]
    refine Filter.Tendsto.if tendsto_const_nhds (hx.comp (Filter.tendsto_comap_iff.2 ?_))
    refine tendsto_ofDepth.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact (continuous_snd.tendsto' p 0 hp).mono_left inf_le_left
    · exact Filter.eventually_inf_principal.2 (.of_forall fun _ h => h)
  · have h0 : (0 : ℝ) < p.2 := lt_of_le_of_ne p.2.2.1 fun h => hp (Subtype.ext h.symm)
    have h1 : ContinuousAt (fun q : unitInterval × unitInterval => i (v (q.1, ofDepth q.2))) p := by
      refine (hi.comp hv).continuousAt.comp (continuousAt_fst.prodMk ?_)
      exact continuous_real_toNNReal.continuousAt.comp
        ((((continuous_subtype_val.comp continuous_snd).continuousAt).inv₀ h0.ne').sub
          continuousAt_const)
    refine h1.congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hp)] with q hq
    exact (if_neg hq).symm

theorem range_triangle {Y X : Type*} (i : Y → X) (v : unitInterval × ℝ≥0 → Y) (x : X) :
    range (triangle i v x) = insert x (i '' range v) := by
  ext y
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hp : p.2 = 0
    · exact Or.inl (if_pos hp)
    · exact Or.inr ⟨_, mem_range_self _, (if_neg hp).symm⟩
  · rintro (rfl | ⟨_, ⟨p, rfl⟩, rfl⟩)
    · exact ⟨(0, 0), if_pos rfl⟩
    · refine ⟨(p.1, depth p.2), (if_neg (depth_ne_zero _)).trans ?_⟩
      rw [show ofDepth (depth p.2) = p.2 from depth_injective (depth_ofDepth (depth_ne_zero _))]

/-- The closure of a region whose half strips end at different points `x v` of the boundary has
these vertices. -/
theorem isCorner_closure {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X] [T2Space X]
    {i : Y → X} (hi : Topology.IsOpenEmbedding i) {P A B : Set Y} (hA : IsClosed A)
    (hB : IsClosed B) {V : Set (unitInterval × ℝ≥0 → Y)} (hfin : V.Finite)
    (hV : ∀ v ∈ V, Topology.IsClosedEmbedding v ∧ range v ⊆ P ∧ v ⁻¹' A = {p | p.1 = 0} ∧
      v ⁻¹' B = {p | p.1 = 1})
    (hK : IsCompact (closure (P \ ⋃ v ∈ V, range v))) {x : (unitInterval × ℝ≥0 → Y) → X}
    (hx : InjOn x V) (hxi : ∀ v ∈ V, x v ∉ range i)
    (hlim : ∀ v ∈ V, Filter.Tendsto (i ∘ v) (Filter.comap Prod.snd Filter.atTop) (𝓝 (x v))) :
    closure (i '' P) \ range i = x '' V ∧
      x '' V ⊆ closure (i '' A) ∩ closure (i '' B) ∧
      ∀ v ∈ V, IsCorner (closure (i '' P)) (closure (i '' A)) (closure (i '' B)) (x v) := by
  set K := closure (P \ ⋃ v ∈ V, range v)
  have hc : ∀ {K : Set Y}, IsClosed K → ∀ y, i y ∈ closure (i '' K) ↔ y ∈ K := fun hK y => by
    rw [← mem_preimage, ← hi.isInducing.closure_eq_preimage_closure_image, hK.closure_eq]
  have htc : ∀ v ∈ V, Continuous (triangle i v (x v)) := fun v hv =>
    continuous_triangle hi.continuous (hV v hv).1.continuous (hlim v hv)
  have hsub : closure (i '' P) ⊆ i '' K ∪ ⋃ v ∈ V, range (triangle i v (x v)) := by
    refine closure_minimal ?_ ((hK.image hi.continuous).isClosed.union
      (hfin.isClosed_biUnion fun v hv => (isCompact_range (htc v hv)).isClosed))
    rintro _ ⟨y, hy, rfl⟩
    by_cases h : y ∈ ⋃ v ∈ V, range v
    · obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨v, hv, range_triangle i v _ ▸ Or.inr (mem_image_of_mem i hyv)⟩)
    · exact Or.inl (mem_image_of_mem i (subset_closure ⟨hy, h⟩))
  -- the sides of the half strips end at the vertices
  have hside : ∀ v ∈ V, ∀ (E : Set Y) (s : unitInterval), (∀ t, v (s, t) ∈ E) →
      x v ∈ closure (i '' E) := fun v hv E s h => by
    have ht : Filter.Tendsto (fun t : ℝ≥0 => (s, t)) Filter.atTop
        (Filter.comap Prod.snd Filter.atTop) := Filter.tendsto_comap_iff.2 Filter.tendsto_id
    exact mem_closure_of_tendsto ((hlim v hv).comp ht)
      (.of_forall fun t => mem_image_of_mem i (h t))
  have hvA : ∀ v ∈ V, x v ∈ closure (i '' A) := fun v hv =>
    hside v hv A 0 fun t => (hV v hv).2.2.1.superset rfl
  have hvB : ∀ v ∈ V, x v ∈ closure (i '' B) := fun v hv =>
    hside v hv B 1 fun t => (hV v hv).2.2.2.superset rfl
  have hvP : ∀ v ∈ V, x v ∈ closure (i '' P) := fun v hv =>
    hside v hv P 0 fun t => (hV v hv).2.1 (mem_range_self _)
  refine ⟨Subset.antisymm ?_ ?_, ?_, fun v hv => ⟨triangle i v (x v), htc v hv, ?_, ?_, ?_, ?_, ?_,
    ?_⟩⟩
  · rintro y ⟨hy, hyi⟩
    rcases hsub hy with ⟨z, -, rfl⟩ | h
    · exact absurd (mem_range_self z) hyi
    · obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      rw [range_triangle] at h
      rcases h with rfl | ⟨z, -, rfl⟩
      exacts [mem_image_of_mem x hv, absurd (mem_range_self z) hyi]
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hvP v hv, hxi v hv⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact ⟨hvA v hv, hvB v hv⟩
  · rw [range_triangle]
    exact insert_subset (hvP v hv) ((image_mono (hV v hv).2.1).trans subset_closure)
  · have hcl : IsClosed (i '' K ∪ ⋃ w ∈ V \ {v}, range (triangle i w (x w))) :=
      (hK.image hi.continuous).isClosed.union ((hfin.subset sdiff_subset).isClosed_biUnion
        fun w hw => (isCompact_range (htc w hw.1)).isClosed)
    refine mem_nhdsWithin.2 ⟨_, hcl.isOpen_compl, ?_, ?_⟩
    · rintro (⟨z, -, hz⟩ | h)
      · exact hxi v hv ⟨z, hz⟩
      · obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
        rw [range_triangle] at h
        rcases h with h | ⟨z, -, hz⟩
        exacts [hw.2 (hx hw.1 hv h.symm), hxi v hv ⟨z, hz⟩]
    · rintro y ⟨hy, hyP⟩
      rcases hsub hyP with h | h
      · exact absurd (Or.inl h) hy
      · obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
        by_cases hwv : w = v
        · exact hwv ▸ h
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨w, ⟨hw, hwv⟩, h⟩)) hy
  · ext p
    refine ⟨fun h => ?_, fun h => if_pos h⟩
    by_contra hp
    exact hxi v hv ⟨_, (if_neg hp).symm.trans h⟩
  · intro p hp p' hp' h
    have h' := (hV v hv).1.injective (hi.injective
      ((if_neg hp).symm.trans (h.trans (if_neg hp'))))
    refine Prod.ext (congrArg Prod.fst h' :) ?_
    rw [← depth_ofDepth hp, ← depth_ofDepth hp', show ofDepth p.2 = ofDepth p'.2 from
      congrArg Prod.snd h']
  · ext p
    by_cases hp : p.2 = 0
    · refine iff_of_true ?_ (Or.inr hp)
      rw [mem_preimage, triangle, if_pos hp]
      exact hvA v hv
    · rw [mem_preimage, triangle, if_neg hp, hc hA]
      exact (Set.ext_iff.1 (hV v hv).2.2.1 _).trans (or_iff_left hp).symm
  · ext p
    by_cases hp : p.2 = 0
    · refine iff_of_true ?_ (Or.inr hp)
      rw [mem_preimage, triangle, if_pos hp]
      exact hvB v hv
    · rw [mem_preimage, triangle, if_neg hp, hc hB]
      exact (Set.ext_iff.1 (hV v hv).2.2.2 _).trans (or_iff_left hp).symm

/-! ### The surface diagrams of the source -/

/-- A surface diagram of the source: on a surface `X` with boundary, whose interior is the image of
`i`, the closed subsurface `P` is bounded by edges `A` and `B` and meets the boundary in its
vertices alone, the finitely many points that edges of the two kinds share, at each of which an edge
`A` meets an edge `B`; the lower curves miss `B` and the upper ones miss `A`. -/
def IsSurfaceDiagram {X : Type*} [TopologicalSpace X] (i : S → X) (α β : ι → Set S)
    (P A B : Set X) : Prop :=
  (IsClosed P ∧ IsSubsurface (i ⁻¹' P)) ∧ (IsClosed A ∧ IsClosed B ∧ frontier P = A ∪ B) ∧
    (P \ range i = A ∩ B ∧ (A ∩ B).Finite ∧ ∀ x ∈ A ∩ B, IsCorner P A B x) ∧
    ∀ k, Disjoint (α k) (i ⁻¹' B) ∧ Disjoint (β k) (i ⁻¹' A)

/-- Every surface diagram of the source has a decomposed diagram. -/
theorem exists_decomposedDiagram_of_isSurfaceDiagram {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {α β : ι → Set S} {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] {i : S → X} (hi : Topology.IsOpenEmbedding i) (hd : DenseRange i)
    (hb : ¬ Function.Surjective i) {P A B : Set X} (h : IsSurfaceDiagram i α β P A B) :
    ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace ℂ S') (_ : RiemannSurface S')
      (α' β' : ι → Set S') (Q : DecomposedDiagram α β α' β'),
      Q.region = i ⁻¹' P ∧ Q.edgeA = i ⁻¹' A ∧ Q.edgeB = i ⁻¹' B := by
  obtain ⟨⟨hP, hs⟩, ⟨hA, hB, hf⟩, ⟨hv, hn, hx⟩, hc⟩ := h
  refine exists_decomposedDiagram hs ?_ (hA.preimage hi.continuous) (hB.preimage hi.continuous) ?_
    ?_ (hasCorners_of_isCorner hi hP hv hn hx) (fun k => (hc k).1) fun k => (hc k).2
  · by_contra hn
    have hu : P = univ := by
      rw [← hP.closure_eq, ← univ_subset_iff, ← hd.closure_range]
      refine closure_mono ?_
      rintro _ ⟨x, rfl⟩
      by_contra hx
      exact hn ⟨x, hx⟩
    rw [hu, frontier_univ] at hf
    rw [hu, (union_empty_iff.1 hf.symm).1, empty_inter, sdiff_eq_empty] at hv
    exact hb (range_eq_univ.1 (univ_subset_iff.1 hv))
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h : i x ∈ P \ range i := hv ▸ ⟨hx, hx'⟩
    exact h.2 ⟨x, rfl⟩
  · rw [← hi.isOpenMap.preimage_frontier_eq_frontier_preimage hi.continuous, hf, preimage_union]

/-- Conversely a region here is a surface diagram of the source if its half strips end at different
points of the boundary. -/
theorem isSurfaceDiagram_closure {X : Type*} [TopologicalSpace X] [T2Space X] {i : S → X}
    (hi : Topology.IsOpenEmbedding i) (Q : DecomposedDiagram α β α' β')
    {V : Set (unitInterval × ℝ≥0 → S)} (hfin : V.Finite)
    (hV : ∀ v ∈ V, Topology.IsClosedEmbedding v ∧ range v ⊆ Q.region ∧
      v ⁻¹' Q.edgeA = {p | p.1 = 0} ∧ v ⁻¹' Q.edgeB = {p | p.1 = 1})
    (hK : IsCompact (closure (Q.region \ ⋃ v ∈ V, range v)))
    {x : (unitInterval × ℝ≥0 → S) → X} (hx : InjOn x V) (hxi : ∀ v ∈ V, x v ∉ range i)
    (hlim : ∀ v ∈ V, Filter.Tendsto (i ∘ v) (Filter.comap Prod.snd Filter.atTop) (𝓝 (x v))) :
    IsSurfaceDiagram i α β (closure (i '' Q.region)) (closure (i '' Q.edgeA))
      (closure (i '' Q.edgeB)) := by
  have hc : ∀ {K : Set S}, IsClosed K → i ⁻¹' closure (i '' K) = K := fun hK => by
    rw [← hi.isInducing.closure_eq_preimage_closure_image, hK.closure_eq]
  have hP := hc Q.isSubsurface.1
  have hA := hc Q.isClosed_edges.1
  have hB := hc Q.isClosed_edges.2
  obtain ⟨hvP, hvAB, hcor⟩ := isCorner_closure hi Q.isClosed_edges.1 Q.isClosed_edges.2 hfin hV hK
    hx hxi hlim
  have hfr : i ⁻¹' frontier (closure (i '' Q.region)) = Q.edgeA ∪ Q.edgeB := by
    rw [hi.isOpenMap.preimage_frontier_eq_frontier_preimage hi.continuous, hP, Q.frontier_region]
  have hsub : ∀ {E : Set S}, E ⊆ Q.edgeA ∪ Q.edgeB →
      closure (i '' E) ⊆ frontier (closure (i '' Q.region)) := fun hE =>
    isClosed_frontier.closure_subset_iff.2 (image_subset_iff.2 (hE.trans hfr.superset))
  have hv' : closure (i '' Q.edgeA) ∩ closure (i '' Q.edgeB) = x '' V := by
    refine Subset.antisymm (fun y hy => hvP ▸ ⟨closure_mono (image_mono
      (subset_union_left.trans (edges_subset Q))) hy.1, ?_⟩) hvAB
    rintro ⟨z, rfl⟩
    exact Set.disjoint_left.1 Q.disjoint_edges (hA.subset hy.1) (hB.subset hy.2)
  refine ⟨⟨isClosed_closure, hP.symm ▸ Q.isSubsurface⟩, ⟨isClosed_closure, isClosed_closure, ?_⟩,
    ⟨hvP.trans hv'.symm, hv' ▸ hfin.image x, ?_⟩,
    fun k => ⟨hB.symm ▸ Q.disjoint_lower k, hA.symm ▸ Q.disjoint_upper k⟩⟩
  · refine Subset.antisymm (fun y hy => ?_)
      (union_subset (hsub subset_union_left) (hsub subset_union_right))
    by_cases hr : y ∈ range i
    · obtain ⟨z, rfl⟩ := hr
      have hz : z ∈ Q.edgeA ∪ Q.edgeB := hfr ▸ hy
      exact hz.imp (fun h => subset_closure ⟨z, h, rfl⟩) fun h => subset_closure ⟨z, h, rfl⟩
    · exact Or.inl (hvAB (hvP ▸ ⟨isClosed_closure.frontier_subset hy, hr⟩)).1
  · rw [hv']
    rintro _ ⟨v, hv, rfl⟩
    exact hcor v hv

/-- The open unit disc. -/
def disc : TopologicalSpace.Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

/-- The inclusion in the closed disc. -/
def discInclusion (z : disc) : Metric.closedBall (0 : ℂ) 1 := ⟨z, Metric.ball_subset_closedBall z.2⟩

theorem dist_ofReal_sq (z : ℂ) (σ : ℝ) : dist z σ ^ 2 = (z.re - σ) ^ 2 + z.im ^ 2 := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

/-- A point of the closed disc at distance `√2` from `±1` is a limit of points further away. -/
theorem mem_closure_of_dist_eq {σ : ℝ} (hσ : σ ^ 2 = 1) {z : Metric.closedBall (0 : ℂ) 1}
    (hz : dist (z : ℂ) σ = √2) :
    z ∈ closure {w : Metric.closedBall (0 : ℂ) 1 | √2 < dist (w : ℂ) σ} := by
  have hσ' : ‖(σ : ℂ)‖ = 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (sq_eq_sq₀ (abs_nonneg σ) zero_le_one).1 (by rw [sq_abs, hσ, one_pow])
  have hz1 : ‖(z : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * 2 < ε :=
    ⟨min 1 (ε / 4), by positivity, min_le_left _ _, by linarith [min_le_right 1 (ε / 4)]⟩
  have hw : (z : ℂ) - (t : ℂ) * (z + σ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, show (z : ℂ) - (t : ℂ) * (z + σ) = ((1 - t : ℝ) : ℂ) * z - t * σ by
      push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hσ', Real.norm_of_nonneg ht0.le,
      Real.norm_of_nonneg (sub_nonneg.2 ht1)]
    nlinarith
  refine ⟨⟨_, hw⟩, lt_of_pow_lt_pow_left₀ 2 dist_nonneg ?_, ?_⟩
  · have h1 := dist_ofReal_sq z σ
    have h2 : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im ≤ 1 := by
      rw [← Complex.normSq_apply, ← Complex.sq_norm]
      exact pow_le_one₀ (norm_nonneg _) hz1
    rw [hz, Real.sq_sqrt zero_le_two] at h1
    rw [Real.sq_sqrt zero_le_two, dist_ofReal_sq]
    simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, add_zero]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 ht1), pow_pos ht0 2,
      mul_nonneg (mul_nonneg ht0.le (sub_nonneg.2 ht1)) (sub_nonneg.2 h2)]
  · rw [Subtype.dist_eq, dist_eq_norm]
    refine lt_of_le_of_lt ?_ htε
    rw [sub_sub_cancel, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) ht0.le

theorem isOpenEmbedding_discInclusion : Topology.IsOpenEmbedding discInclusion :=
  .inclusion Metric.ball_subset_closedBall
    (Metric.isOpen_ball.preimage continuous_subtype_val)

/-- The distance from a point is a regular function at the points of the disc at distance `√2`. -/
theorem exists_edgeFunction {σ : ℝ} {q : disc} (hq : dist (q : ℂ) σ = √2) :
    ∃ φ : disc → ℝ, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ φ q ∧ mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) φ q ≠ 0 ∧
      ∀ x : disc, dist (x : ℂ) σ ≤ √2 ↔ 0 ≤ φ x := by
  have hc : ContDiff ℝ ∞ fun z : ℂ => 2 - ‖z - σ‖ ^ 2 :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨fun z => 2 - ‖(z : ℂ) - σ‖ ^ 2, (hc.contMDiff.comp contMDiff_subtype_val) q,
    fun h0 => ?_, fun x => ?_⟩
  · have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) q
      (g := fun z : ℂ => 2 - ‖z - σ‖ ^ 2) (f := (Subtype.val : disc → ℂ))
      ((hc.contMDiff _).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1) q).mdifferentiableAt one_ne_zero)
    rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h1
    have h2 : fderiv ℝ (fun z : ℂ => 2 - ‖z - σ‖ ^ 2) (q : ℂ) ((q : ℂ) - σ) = 0 :=
      congrArg (fun L => L ((q : ℂ) - (σ : ℂ))) (h1.symm.trans h0)
    have h3 : HasFDerivAt (fun z : ℂ => 2 - ‖z - σ‖ ^ 2)
        (-(2 • (innerSL ℝ ((q : ℂ) - σ)).comp (ContinuousLinearMap.id ℝ ℂ))) (q : ℂ) :=
      (((hasFDerivAt_id (𝕜 := ℝ) (q : ℂ)).sub_const (σ : ℂ)).norm_sq).const_sub 2
    rw [h3.fderiv] at h2
    have h4 := dist_ofReal_sq q σ
    rw [hq, Real.sq_sqrt zero_le_two] at h4
    simp at h2
    linarith
  · rw [sub_nonneg, ← dist_eq_norm, Real.le_sqrt dist_nonneg zero_le_two]

/-- The points of the closed disc at distance `√2` from `σ`. -/
def arc (σ : ℝ) : Set (Metric.closedBall (0 : ℂ) 1) := {z | dist (z : ℂ) σ = √2}

/-- The points of the closed disc between the arcs about `1` and `-1`. -/
def bigon : Set (Metric.closedBall (0 : ℂ) 1) :=
  {z | dist (z : ℂ) (1 : ℝ) ≤ √2 ∧ dist (z : ℂ) (-1 : ℝ) ≤ √2}

/-- The point of the disc with the parameters `a` and `b` near the vertex `σ i` of the bigon, which
is at `(0, 0)`. -/
def nearVertex (σ a b : ℝ) : ℂ :=
  ⟨2 * b / ((1 + a) ^ 2 + b ^ 2), σ * (1 - a ^ 2 - b ^ 2) / ((1 + a) ^ 2 + b ^ 2)⟩

theorem nearVertex_spec {σ a b : ℝ} (hσ : σ ^ 2 = 1) (ha : 0 ≤ a) :
    (nearVertex σ a b).re ^ 2 + (nearVertex σ a b).im ^ 2 = 1 - 4 * a / ((1 + a) ^ 2 + b ^ 2) ∧
      (∀ τ : ℝ, dist (nearVertex σ a b) τ ^ 2 =
        1 + τ ^ 2 - 4 * (a + τ * b) / ((1 + a) ^ 2 + b ^ 2)) := by
  have hN : (1 + a) ^ 2 + b ^ 2 ≠ 0 := by positivity
  have h : (nearVertex σ a b).re ^ 2 + (nearVertex σ a b).im ^ 2 =
      1 - 4 * a / ((1 + a) ^ 2 + b ^ 2) := by
    show (2 * b / _) ^ 2 + (σ * (1 - a ^ 2 - b ^ 2) / _) ^ 2 = _
    rw [div_pow, div_pow, mul_pow σ, hσ]
    field_simp
    ring
  refine ⟨h, fun τ => ?_⟩
  rw [dist_ofReal_sq, show ((nearVertex σ a b).re - τ) ^ 2 + (nearVertex σ a b).im ^ 2 =
    ((nearVertex σ a b).re ^ 2 + (nearVertex σ a b).im ^ 2) - 2 * τ * (nearVertex σ a b).re + τ ^ 2
    by ring, h]
  show _ - 2 * τ * (2 * b / ((1 + a) ^ 2 + b ^ 2)) + τ ^ 2 = _
  field_simp
  ring

/-- The parameters of a point of the disc. -/
theorem nearVertex_inverse {σ : ℝ} (hσ : σ ^ 2 = 1) {z : ℂ} (hz : 0 < 1 + σ * z.im) :
    nearVertex σ ((1 - z.re ^ 2 - z.im ^ 2) / (z.re ^ 2 + (1 + σ * z.im) ^ 2))
      (2 * z.re / (z.re ^ 2 + (1 + σ * z.im) ^ 2)) = z := by
  have hM : z.re ^ 2 + (1 + σ * z.im) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hz 2)).ne'
  set M := z.re ^ 2 + (1 + σ * z.im) ^ 2 with hMd
  have him : z.im ^ 2 = (σ * z.im) ^ 2 := by rw [mul_pow, hσ, one_mul]
  have hN : (1 + (1 - z.re ^ 2 - z.im ^ 2) / M) ^ 2 + (2 * z.re / M) ^ 2 = 4 / M := by
    field_simp
    rw [him, hMd]
    ring
  refine Complex.ext ?_ ?_
  · show 2 * (2 * z.re / M) / _ = _
    rw [hN]
    field_simp
    ring
  · show σ * (1 - ((1 - z.re ^ 2 - z.im ^ 2) / M) ^ 2 - (2 * z.re / M) ^ 2) / _ = _
    rw [hN]
    rw [show 1 - ((1 - z.re ^ 2 - z.im ^ 2) / M) ^ 2 - (2 * z.re / M) ^ 2 =
        4 * (σ * z.im) / M by
      field_simp
      rw [him, hMd]
      ring]
    field_simp
    linear_combination z.im * hσ


/-- The parameters are unique. -/
theorem nearVertex_inj {σ a b a' b' : ℝ} (hσ : σ ^ 2 = 1) (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (h : nearVertex σ a b = nearVertex σ a' b') : a = a' ∧ b = b' := by
  have key : ∀ {a b : ℝ}, 0 ≤ a → (1 + a) ^ 2 + b ^ 2 ≠ 0 ∧ (nearVertex σ a b).re ^ 2 +
      (1 + σ * (nearVertex σ a b).im) ^ 2 = 4 / ((1 + a) ^ 2 + b ^ 2) := fun {a b} ha => by
    have hN : (1 + a) ^ 2 + b ^ 2 ≠ 0 := by positivity
    refine ⟨hN, ?_⟩
    show (2 * b / _) ^ 2 + (1 + σ * (σ * (1 - a ^ 2 - b ^ 2) / _)) ^ 2 = _
    rw [← mul_div_assoc, ← mul_assoc, ← sq σ, hσ]
    field_simp
    ring
  obtain ⟨hN, hM⟩ := key (b := b) ha
  obtain ⟨hN', hM'⟩ := key (b := b') ha'
  have h1 := (nearVertex_spec (b := b) hσ ha).1
  have h1' := (nearVertex_spec (b := b') hσ ha').1
  have h2 : 2 * b / ((1 + a) ^ 2 + b ^ 2) = 2 * b' / ((1 + a') ^ 2 + b' ^ 2) :=
    congrArg Complex.re h
  rw [h] at hM h1
  have hNN : (1 + a) ^ 2 + b ^ 2 = (1 + a') ^ 2 + b' ^ 2 := by
    have h3 := hM.symm.trans hM'
    field_simp at h3
    linarith
  rw [hNN] at h1 h2
  have h3 := h1.symm.trans h1'
  field_simp at h2 h3
  exact ⟨by linarith, h2⟩

/-- **The bigon has corners** at the points `±i` of the circle. -/
theorem isCorner_bigon {σ : ℝ} (hσ : σ ^ 2 = 1) {x : Metric.closedBall (0 : ℂ) 1}
    (hx : (x : ℂ) = ⟨0, σ⟩) : IsCorner bigon (arc 1) (arc (-1)) x := by
  have hmem : ∀ p : unitInterval × unitInterval,
      nearVertex σ p.2 (p.2 * (2 * p.1 - 1)) ∈ Metric.closedBall (0 : ℂ) 1 := fun p => by
    have h := (nearVertex_spec (b := p.2 * (2 * p.1 - 1)) hσ p.2.2.1).1
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq, h, sub_le_self_iff]
    exact div_nonneg (mul_nonneg zero_le_four p.2.2.1) (by positivity)
  set e : unitInterval × unitInterval → Metric.closedBall (0 : ℂ) 1 := fun p =>
    ⟨nearVertex σ p.2 (p.2 * (2 * p.1 - 1)), hmem p⟩
  have hN : ∀ p : unitInterval × unitInterval,
      0 < (1 + (p.2 : ℝ)) ^ 2 + (p.2 * (2 * p.1 - 1) : ℝ) ^ 2 := fun p => by
    have := p.2.2.1
    positivity
  have hd : ∀ (p : unitInterval × unitInterval) (τ : ℝ), τ ^ 2 = 1 → dist (e p : ℂ) τ ^ 2 =
      2 - 4 * (p.2 * (1 + τ * (2 * p.1 - 1))) / ((1 + (p.2 : ℝ)) ^ 2 + (p.2 * (2 * p.1 - 1)) ^ 2) :=
    fun p τ hτ => by
      rw [(nearVertex_spec (b := p.2 * (2 * p.1 - 1)) hσ p.2.2.1).2 τ, hτ]
      ring
  have hle : ∀ {z : ℂ} {σ : ℝ}, dist z σ ≤ √2 ↔ dist z σ ^ 2 ≤ 2 :=
    Real.le_sqrt dist_nonneg zero_le_two
  have heq : ∀ {z : ℂ} {σ : ℝ}, dist z σ = √2 ↔ dist z σ ^ 2 = 2 := fun {z σ} => by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine .subtype_mk (Complex.equivRealProdCLM.symm.continuous.comp
      (Continuous.prodMk (.div ?_ ?_ fun p => (hN p).ne') (.div ?_ ?_ fun p => (hN p).ne'))) _ <;>
    fun_prop
  · rintro _ ⟨p, rfl⟩
    constructor
    · rw [hle, hd p 1 (one_pow 2), sub_le_self_iff]
      exact div_nonneg (mul_nonneg zero_le_four (mul_nonneg p.2.2.1 (by linarith [p.1.2.1])))
        (hN p).le
    · rw [hle, hd p (-1) (by norm_num), sub_le_self_iff]
      exact div_nonneg (mul_nonneg zero_le_four (mul_nonneg p.2.2.1 (by linarith [p.1.2.2])))
        (hN p).le
  · refine mem_nhdsWithin.2 ⟨{z | 0 < σ * (z : ℂ).im}, isOpen_lt continuous_const
      (continuous_const.mul (Complex.continuous_im.comp continuous_subtype_val)), ?_, ?_⟩
    · show 0 < σ * (x : ℂ).im
      rw [hx]
      show 0 < σ * σ
      rw [← sq, hσ]
      exact one_pos
    · rintro z ⟨hz, hz1, hz2⟩
      rw [hle, dist_ofReal_sq] at hz1 hz2
      have hM : 0 < (z : ℂ).re ^ 2 + (1 + σ * (z : ℂ).im) ^ 2 := by
        have : 0 < σ * (z : ℂ).im := hz
        positivity
      have hinv := nearVertex_inverse hσ (add_pos one_pos hz)
      set a := (1 - (z : ℂ).re ^ 2 - (z : ℂ).im ^ 2) / ((z : ℂ).re ^ 2 + (1 + σ * (z : ℂ).im) ^ 2)
        with ha
      set b := 2 * (z : ℂ).re / ((z : ℂ).re ^ 2 + (1 + σ * (z : ℂ).im) ^ 2) with hb
      have hab : 0 ≤ a + b := by
        rw [ha, hb, ← add_div]
        exact div_nonneg (by linarith) hM.le
      have hab' : b ≤ a := by
        rw [ha, hb]
        exact div_le_div_of_nonneg_right (by linarith) hM.le
      have ha0 : 0 ≤ a := by linarith
      have ha1 : a ≤ 1 := (div_le_one hM).2 (by
        have : 0 < σ * (z : ℂ).im := hz
        nlinarith [sq_nonneg (z : ℂ).re, sq_nonneg (z : ℂ).im])
      rcases ha0.eq_or_lt with h0 | h0
      · refine ⟨(0, 0), Subtype.ext ?_⟩
        have hb0 : b = 0 := by linarith
        rw [← hinv, ← h0, hb0]
        show nearVertex σ 0 (0 * _) = _
        rw [zero_mul]
      · refine ⟨(⟨(a + b) / (2 * a), by positivity, (div_le_one (by positivity)).2 (by linarith)⟩,
          ⟨a, ha0, ha1⟩), Subtype.ext ?_⟩
        show nearVertex σ a (a * (2 * ((a + b) / (2 * a)) - 1)) = _
        rw [show a * (2 * ((a + b) / (2 * a)) - 1) = b by field_simp; ring]
        exact hinv
  · ext p
    refine ⟨fun h => ?_, fun h => Subtype.ext ?_⟩
    · have h1 : nearVertex σ p.2 (p.2 * (2 * p.1 - 1)) = nearVertex σ 0 0 := by
        refine (congrArg Subtype.val (h : e p = x)).trans (hx.trans ?_)
        simp [nearVertex]
      exact Subtype.ext (nearVertex_inj hσ p.2.2.1 le_rfl h1).1
    · show nearVertex σ p.2 (p.2 * (2 * p.1 - 1)) = x
      rw [hx, show (p.2 : ℝ) = 0 from congrArg Subtype.val h, zero_mul]
      simp [nearVertex]
  · intro p hp p' _ h
    obtain ⟨h1, h2⟩ := nearVertex_inj hσ p.2.2.1 p'.2.2.1 (congrArg Subtype.val h)
    have hp0 : (p.2 : ℝ) ≠ 0 := fun h => hp (Subtype.ext h)
    rw [← h1] at h2
    exact Prod.ext (Subtype.ext (by linarith [mul_left_cancel₀ hp0 h2])) (Subtype.ext h1)
  · ext p
    refine heq.trans ?_
    rw [hd p 1 (one_pow 2), sub_eq_self, div_eq_zero_iff, or_iff_left (hN p).ne', mul_eq_zero,
      or_iff_right four_ne_zero, mul_eq_zero, or_comm]
    exact or_congr ⟨fun h => Subtype.ext (show (p.1 : ℝ) = 0 by linarith), fun h => by
      rw [show (p.1 : ℝ) = 0 from congrArg Subtype.val h]; norm_num⟩
      ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
  · ext p
    refine heq.trans ?_
    rw [hd p (-1) (by norm_num), sub_eq_self, div_eq_zero_iff, or_iff_left (hN p).ne', mul_eq_zero,
      or_iff_right four_ne_zero, mul_eq_zero, or_comm]
    exact or_congr ⟨fun h => Subtype.ext (show (p.1 : ℝ) = 1 by linarith), fun h => by
      rw [show (p.1 : ℝ) = 1 from congrArg Subtype.val h]; norm_num⟩
      ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩

/-- **The bigon in the disc** with the vertices `±i` on the boundary is a surface diagram of the
source. -/
theorem isSurfaceDiagram_bigon : IsSurfaceDiagram discInclusion (Empty.elim : Empty → Set disc)
    Empty.elim bigon (arc 1) (arc (-1)) := by
  have hcont : ∀ σ : ℝ, Continuous fun z : Metric.closedBall (0 : ℂ) 1 => dist (z : ℂ) σ :=
    fun σ => continuous_subtype_val.dist continuous_const
  have hle : ∀ {z : ℂ} {σ : ℝ}, dist z σ ≤ √2 ↔ dist z σ ^ 2 ≤ 2 :=
    Real.le_sqrt dist_nonneg zero_le_two
  have heq : ∀ {z : ℂ} {σ : ℝ}, dist z σ = √2 ↔ dist z σ ^ 2 = 2 := fun {z σ} => by
    rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two]
  -- the distances of a point from `1` and `-1`
  have hsum : ∀ z : ℂ, dist z (1 : ℝ) ^ 2 + dist z (-1 : ℝ) ^ 2 = 2 * ‖z‖ ^ 2 + 2 := fun z => by
    rw [dist_ofReal_sq, dist_ofReal_sq, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hclosed : IsClosed bigon :=
    (isClosed_le (hcont 1) continuous_const).inter (isClosed_le (hcont (-1)) continuous_const)
  have hsub : ∀ z ∈ arc 1 ∪ arc (-1), z ∈ bigon := fun z hz => by
    have h := hsum z
    have hz1 := pow_le_one₀ (n := 2) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
    rcases hz with hz | hz <;>
      exact ⟨hle.2 (by linarith [heq.1 hz]), hle.2 (by linarith [heq.1 hz])⟩
  have hfr : frontier bigon = arc 1 ∪ arc (-1) := by
    refine Subset.antisymm (fun z hz => ?_) fun z hz => ?_
    · obtain ⟨h1, h2⟩ := hclosed.frontier_subset hz
      by_contra hn
      obtain ⟨hn1, hn2⟩ := not_or.1 hn
      exact hz.2 (mem_interior.2 ⟨_, fun w hw => ⟨hw.1.le, hw.2.le⟩,
        (isOpen_lt (hcont 1) continuous_const).inter (isOpen_lt (hcont (-1)) continuous_const),
        lt_of_le_of_ne h1 hn1, lt_of_le_of_ne h2 hn2⟩)
    · rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure (hsub z hz), ?_⟩
      rcases hz with hz | hz
      · exact closure_mono (fun w hw h => h.1.not_gt hw) (mem_closure_of_dist_eq (by norm_num) hz)
      · exact closure_mono (fun w hw h => h.2.not_gt hw) (mem_closure_of_dist_eq (by norm_num) hz)
  refine ⟨⟨hclosed, hclosed.preimage isOpenEmbedding_discInclusion.continuous, fun q hq => ?_⟩,
    ⟨isClosed_eq (hcont 1) continuous_const, isClosed_eq (hcont (-1)) continuous_const, hfr⟩,
    ⟨?_, ?_⟩, fun k => k.elim⟩
  · rw [← isOpenEmbedding_discInclusion.isOpenMap.preimage_frontier_eq_frontier_preimage
      isOpenEmbedding_discInclusion.continuous, hfr] at hq
    have h := hsum q
    have hq1 := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 q.2) two_ne_zero
    have hlt : ∀ {σ : ℝ}, dist (q : ℂ) σ ^ 2 < 2 → ∀ᶠ x : disc in 𝓝 q, dist (x : ℂ) σ ≤ √2 :=
      fun hσ => ((continuous_subtype_val.dist continuous_const).continuousAt.eventually_lt_const
        ((Real.lt_sqrt dist_nonneg).2 hσ)).mono fun _ => le_of_lt
    rcases hq with (hq : dist (q : ℂ) (1 : ℝ) = √2) | (hq : dist (q : ℂ) (-1 : ℝ) = √2)
    · obtain ⟨φ, hφ, hd, he⟩ := exists_edgeFunction hq
      exact ⟨φ, hφ, hd, (hlt (by linarith [heq.1 hq])).mono fun x hx =>
        (and_iff_left hx).trans (he x)⟩
    · obtain ⟨φ, hφ, hd, he⟩ := exists_edgeFunction hq
      exact ⟨φ, hφ, hd, (hlt (by linarith [heq.1 hq])).mono fun x hx =>
        (and_iff_right hx).trans (he x)⟩
  · ext z
    have h := hsum z
    refine ⟨fun ⟨hz, hr⟩ => ?_, fun hz => ⟨hsub z (Or.inl hz.1), ?_⟩⟩
    · have h1 : 1 ≤ ‖(z : ℂ)‖ ^ 2 := one_le_pow₀ (not_lt.1 fun h => hr
        ⟨⟨z, mem_ball_zero_iff.2 h⟩, rfl⟩)
      exact ⟨heq.2 (by linarith [hle.1 hz.1, hle.1 hz.2]),
        heq.2 (by linarith [hle.1 hz.1, hle.1 hz.2])⟩
    · rintro ⟨q, rfl⟩
      have hq1 : ‖(discInclusion q : ℂ)‖ ^ 2 < 1 :=
        pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 q.2) two_ne_zero
      linarith [heq.1 hz.1, heq.1 hz.2]
  · have hv : ∀ z ∈ arc 1 ∩ arc (-1), (z : ℂ).im ^ 2 = 1 ∧ (z : ℂ) = ⟨0, (z : ℂ).im⟩ := by
      intro z hz
      have h1 := heq.1 hz.1
      have h2 := heq.1 hz.2
      rw [dist_ofReal_sq] at h1 h2
      have hre : (z : ℂ).re = 0 := by linarith
      rw [hre] at h1
      exact ⟨by linarith, Complex.ext hre rfl⟩
    refine ⟨((toFinite {(⟨0, 1⟩ : ℂ), ⟨0, -1⟩}).preimage Subtype.val_injective.injOn).subset
      fun z hz => ?_, fun z hz => isCorner_bigon (hv z hz).1 (hv z hz).2⟩
    obtain ⟨h1, h2⟩ := hv z hz
    exact (sq_eq_one_iff.1 h1).imp (fun h => h2.trans (by rw [h])) fun h => h2.trans (by rw [h])

/-- Inside the disc an arc is connected. -/
theorem isPreconnected_arc {τ : ℝ} (hτ : τ ^ 2 = 1) :
    IsPreconnected (discInclusion ⁻¹' arc τ) := by
  have hspec : ∀ t : ℝ, 0 < t → ‖nearVertex 1 t (-(τ * t))‖ < 1 ∧
      dist (nearVertex 1 t (-(τ * t))) τ = √2 := fun t ht => by
    obtain ⟨h1, h2⟩ := nearVertex_spec (b := -(τ * t)) (one_pow 2) ht.le
    constructor
    · rw [← sq_lt_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, h1,
        sub_lt_self_iff]
      positivity
    · rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg 2), Real.sq_sqrt zero_le_two, h2,
        show t + τ * -(τ * t) = 0 by linear_combination -t * hτ, hτ]
      norm_num
  have himg : Subtype.val '' (discInclusion ⁻¹' arc τ) =
      (fun t => nearVertex 1 t (-(τ * t))) '' Ioi 0 := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hq1 : (q : ℂ).re ^ 2 + (q : ℂ).im ^ 2 < 1 := by
        have h := pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 q.2) two_ne_zero
        rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
      have hq2 : ((q : ℂ).re - τ) ^ 2 + (q : ℂ).im ^ 2 = 2 := by
        rw [← dist_ofReal_sq, show dist (q : ℂ) τ = √2 from hq, Real.sq_sqrt zero_le_two]
      have him : 0 < 1 + 1 * (q : ℂ).im := by nlinarith [sq_nonneg (q : ℂ).re]
      refine ⟨_, div_pos (by linarith : 0 < 1 - (q : ℂ).re ^ 2 - (q : ℂ).im ^ 2)
        (add_pos_of_nonneg_of_pos (sq_nonneg (q : ℂ).re) (pow_pos him 2)), ?_⟩
      refine Eq.trans (congrArg (nearVertex 1 _) ?_) (nearVertex_inverse (one_pow 2) him)
      rw [← mul_div_assoc, ← neg_div]
      congr 1
      linear_combination τ * hq2 + (2 * (q : ℂ).re - τ) * hτ
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨_, mem_ball_zero_iff.2 (hspec t ht).1⟩, (hspec t ht).2, rfl⟩
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1
    (himg ▸ isPreconnected_Ioi.image _ ?_)
  have hN : ∀ t ∈ Ioi (0 : ℝ), (1 + t) ^ 2 + (-(τ * t)) ^ 2 ≠ 0 := fun t ht => by
    have : 0 < t := ht
    positivity
  exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (.prodMk
    (.div (by fun_prop) (by fun_prop) hN) (.div (by fun_prop) (by fun_prop) hN))

/-- **The two arcs of the bigon are edges of different kinds.** -/
theorem edges_bigon (Q : DecomposedDiagram (Empty.elim : Empty → Set disc) Empty.elim α' β')
    (h : Q.region = discInclusion ⁻¹' bigon) :
    (Q.edgeA = discInclusion ⁻¹' arc 1 ∧ Q.edgeB = discInclusion ⁻¹' arc (-1)) ∨
      (Q.edgeA = discInclusion ⁻¹' arc (-1) ∧ Q.edgeB = discInclusion ⁻¹' arc 1) := by
  have hu : Q.edgeA ∪ Q.edgeB = discInclusion ⁻¹' arc 1 ∪ discInclusion ⁻¹' arc (-1) := by
    rw [← Q.frontier_region, h, ← isOpenEmbedding_discInclusion.isOpenMap
      |>.preimage_frontier_eq_frontier_preimage isOpenEmbedding_discInclusion.continuous,
      isSurfaceDiagram_bigon.2.1.2.2, preimage_union]
  -- the bigon is not compact
  have hnc : ¬ IsCompact Q.region := fun hc => by
    have hI : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ q ∈ Q.region, (q : ℂ) = t * Complex.I := fun t h0 h1 => by
      have ht : ‖(t * Complex.I : ℂ)‖ = t := by simp [abs_of_nonneg h0]
      refine ⟨⟨t * Complex.I, mem_ball_zero_iff.2 (ht.trans_lt h1)⟩, h ▸ ?_, rfl⟩
      constructor <;>
      · rw [Real.le_sqrt dist_nonneg zero_le_two]
        refine (dist_ofReal_sq _ _).trans_le ?_
        show ((t * Complex.I : ℂ).re - _) ^ 2 + (t * Complex.I : ℂ).im ^ 2 ≤ 2
        simp
        nlinarith
    obtain ⟨q₀, hq₀, -⟩ := hI 0 le_rfl one_pos
    obtain ⟨q, hq, hmax⟩ := hc.exists_isMaxOn ⟨q₀, hq₀⟩
      (Complex.continuous_im.comp continuous_subtype_val).continuousOn
    have hq1 : (q : ℂ).im < 1 :=
      (Complex.im_le_norm _).trans_lt (mem_ball_zero_iff.1 q.2)
    have hq0 : 0 ≤ (q : ℂ).im := by
      obtain ⟨p, hp, hp'⟩ := hI 0 le_rfl one_pos
      simpa [hp'] using hmax hp
    obtain ⟨p, hp, hp'⟩ := hI (((q : ℂ).im + 1) / 2) (by linarith) (by linarith)
    have := hmax hp
    simp [hp'] at this
    linarith
  have hA : Q.edgeA ≠ ∅ := fun hA => hnc (isCompact_of_disjoint Q Q.isSubsurface.1 (by simp)
    subset_rfl (.inl (hA ▸ disjoint_empty _)))
  have hB : Q.edgeB ≠ ∅ := fun hB => hnc (isCompact_of_disjoint Q Q.isSubsurface.1 (by simp)
    subset_rfl (.inr (hB ▸ disjoint_empty _)))
  have key : ∀ {A B X Y : Set disc}, Disjoint A B → A ∪ B = X ∪ Y → X ⊆ A → Y ⊆ B →
      A = X ∧ B = Y := fun hAB hu hX hY =>
    ⟨Subset.antisymm (fun z hz => (hu.subset (.inl hz)).resolve_right fun h =>
      Set.disjoint_left.1 hAB hz (hY h)) hX, Subset.antisymm (fun z hz =>
      (hu.subset (.inr hz)).resolve_left fun h => Set.disjoint_left.1 hAB (hX h) hz) hY⟩
  have hside : ∀ {τ : ℝ}, τ ^ 2 = 1 → discInclusion ⁻¹' arc τ ⊆ Q.edgeA ∪ Q.edgeB →
      discInclusion ⁻¹' arc τ ⊆ Q.edgeA ∨ discInclusion ⁻¹' arc τ ⊆ Q.edgeB := fun hτ hs =>
    isPreconnected_iff_subset_of_disjoint_closed.1 (isPreconnected_arc hτ) _ _ Q.isClosed_edges.1
      Q.isClosed_edges.2 hs (by rw [Q.disjoint_edges.inter_eq, inter_empty])
  have hτ : (-1 : ℝ) ^ 2 = 1 := by norm_num
  rcases hside (one_pow 2) (subset_union_left.trans hu.superset) with h1 | h1 <;>
    rcases hside hτ (subset_union_right.trans hu.superset) with h2 | h2
  · exact absurd (Q.disjoint_edges.symm.eq_bot_of_le
      (subset_union_right.trans (hu.subset.trans (union_subset h1 h2)))) hB
  · exact .inl (key Q.disjoint_edges hu h1 h2)
  · exact .inr (key Q.disjoint_edges (hu.trans (union_comm _ _)) h2 h1)
  · exact absurd (Q.disjoint_edges.eq_bot_of_le
      (subset_union_left.trans (hu.subset.trans (union_subset h1 h2)))) hA

/-! ### Example: a bigon in the sphere with three holes -/

/-- The plane without two points, the interior of a sphere with three holes. -/
def plane : TopologicalSpace.Opens ℂ :=
  ⟨{-(1 / 4 : ℂ), (5 / 4 : ℂ)}ᶜ, (Set.toFinite _).isClosed.isOpen_compl⟩

/-- The part of the surface where the real part lies in `s`. -/
def part (s : Set ℝ) : Set plane := {z | (z : ℂ).re ∈ s}

theorem frontier_part (s : Set ℝ) : frontier (part s) = part (frontier s) := by
  refine (plane.isOpen.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
    continuous_subtype_val (Complex.re ⁻¹' s)).symm.trans ?_
  rw [Complex.frontier_preimage_re]
  rfl

theorem isClosed_part {s : Set ℝ} (hs : IsClosed s) : IsClosed (part s) :=
  hs.preimage (Complex.continuous_re.comp continuous_subtype_val)

theorem isOpen_part {s : Set ℝ} (hs : IsOpen s) : IsOpen (part s) :=
  hs.preimage (Complex.continuous_re.comp continuous_subtype_val)

/-- A part over a closed interval is a subsurface. -/
theorem isSubsurface_part {s : Set ℝ} (hs : IsClosed s)
    (h : ∀ t ∈ frontier s, ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ deriv f t ≠ 0 ∧
      ∀ᶠ r in 𝓝 t, r ∈ s ↔ 0 ≤ f r) : IsSubsurface (part s) := by
  refine ⟨isClosed_part hs, fun q hq => ?_⟩
  rw [frontier_part] at hq
  obtain ⟨f, hf, hd, hs⟩ := h _ hq
  have hc : ContDiff ℝ ∞ fun z : ℂ => f z.re := hf.comp Complex.reCLM.contDiff
  refine ⟨fun z => f (z : ℂ).re, (hc.contMDiff.comp contMDiff_subtype_val) q, fun h0 => hd ?_,
    (Complex.continuous_re.comp continuous_subtype_val).continuousAt.eventually hs⟩
  have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℝ)) q
    (g := fun z : ℂ => f z.re) (f := (Subtype.val : plane → ℂ))
    ((hc.contMDiff _).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := 1) q).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h1
  have h2 := congrArg (fun L => L (1 : ℂ)) (h1.symm.trans h0)
  have h3 : HasFDerivAt (fun z : ℂ => f z.re)
      ((ContinuousLinearMap.toSpanSingleton ℝ (deriv f (q : ℂ).re)).comp Complex.reCLM) (q : ℂ) :=
    ((hf.differentiable (by simp) _).hasDerivAt.hasFDerivAt).comp (q : ℂ) Complex.reCLM.hasFDerivAt
  rw [h3.fderiv] at h2
  have h4 : (1 : ℂ).re • deriv f (q : ℂ).re = 0 := h2
  simpa using h4

/-- The strip `0 ≤ Re z ≤ 1`, a bigon with both vertices on the outer boundary. -/
theorem isSubsurface_strip : IsSubsurface (part (Icc 0 1)) := by
  refine isSubsurface_part isClosed_Icc fun t ht => ?_
  rw [frontier_Icc zero_le_one] at ht
  rcases ht with rfl | rfl
  · refine ⟨id, contDiff_id, by simp, ?_⟩
    filter_upwards [Iio_mem_nhds (zero_lt_one' ℝ)] with r hr
    exact and_iff_left hr.le
  · refine ⟨fun r => 1 - r, contDiff_const.sub contDiff_id, by simp, ?_⟩
    filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with r hr
    exact (and_iff_right hr.le).trans sub_nonneg.symm

/-- The circle of radius one about `c`. -/
def circleAbout (c : ℂ) : Set plane := {z | dist (z : ℂ) c = 1}

/-- The surface left of the strip with one copy of the strip. -/
def leftPart : TopologicalSpace.Opens plane := ⟨part (Iio 1), isOpen_part isOpen_Iio⟩

/-- The surface right of the strip with the other copy. -/
def rightPart : TopologicalSpace.Opens plane := ⟨part (Ioi 0), isOpen_part isOpen_Ioi⟩

theorem re_lt_of_mem_circle {z : plane} (hz : z ∈ circleAbout (-(1 / 4))) : (z : ℂ).re < 1 := by
  have h := (Complex.abs_re_le_norm ((z : ℂ) - -(1 / 4))).trans_eq
    ((dist_eq_norm _ _).symm.trans hz)
  have h' := (abs_le.1 h).2
  norm_num at h' ⊢
  linarith

theorem re_pos_of_mem_circle {z : plane} (hz : z ∈ circleAbout (5 / 4)) : 0 < (z : ℂ).re := by
  have h := (Complex.abs_re_le_norm ((z : ℂ) - 5 / 4)).trans_eq
    ((dist_eq_norm _ _).symm.trans hz)
  have h' := (abs_le.1 h).1
  norm_num at h' ⊢
  linarith

/-- **The strip decomposes** the sphere with three holes, with a lower circle about the first hole
and an upper one about the second, into two annuli, the first with the lower circle and the second
with the upper one. -/
def strip : DecomposedDiagram (fun _ : Unit => circleAbout (-(1 / 4)))
    (fun _ : Unit => circleAbout (5 / 4))
    (fun _ : Unit =>
      (Sum.inl '' (Subtype.val ⁻¹' circleAbout (-(1 / 4))) : Set (leftPart ⊕ rightPart)))
    (fun _ : Unit =>
      (Sum.inr '' (Subtype.val ⁻¹' circleAbout (5 / 4)) : Set (leftPart ⊕ rightPart))) where
  region := part (Icc 0 1)
  edgeA := part {0}
  edgeB := part {1}
  copyA := Sum.inl '' (Subtype.val ⁻¹' part (Icc 0 1))
  copyB := Sum.inr '' (Subtype.val ⁻¹' part (Icc 0 1))
  proj := Sum.elim Subtype.val Subtype.val
  isSubsurface := isSubsurface_strip
  frontier_region := by
    rw [frontier_part, frontier_Icc zero_le_one]
    rfl
  isClosed_edges := ⟨isClosed_part isClosed_singleton, isClosed_part isClosed_singleton⟩
  disjoint_edges := Set.disjoint_left.2 fun z hz hz' => zero_ne_one (Eq.trans (Eq.symm hz) hz')
  hasCorners := exists_halfStrips Topology.IsEmbedding.subtypeVal zero_lt_one fun z hz => ⟨⟨z, by
    rintro (rfl | rfl)
    · norm_num at hz
    · norm_num at hz⟩, rfl⟩
  disjoint_lower _ := Set.disjoint_left.2 fun z hz hz' => (re_lt_of_mem_circle hz).ne hz'
  disjoint_upper _ := Set.disjoint_left.2 fun z hz hz' => (re_pos_of_mem_circle hz).ne' hz'
  isLocalDiffeomorph := isLocalDiffeomorph_sum_iff.2
    ⟨Manifold.isLocalDiffeomorph_subtype_val _, Manifold.isLocalDiffeomorph_subtype_val _⟩
  bijOn_outside := by
    have hne : ∀ (z : leftPart) (w : rightPart), (z : plane) ∉ part (Icc 0 1) → (z : plane) ≠ w :=
      fun z w hz h => hz ⟨(show (0 : ℝ) < ((z : plane) : ℂ).re from h ▸ w.2).le, le_of_lt z.2⟩
    refine ⟨fun z hz => hz, ?_, fun q hq => ?_⟩
    · rintro (z | z) hz (w | w) hw h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd h (hne z w hz)
      · exact absurd h.symm (hne w z hw)
      · exact congrArg Sum.inr (Subtype.ext h)
    · by_cases h : (q : ℂ).re < 1
      · exact ⟨Sum.inl ⟨q, h⟩, hq, rfl⟩
      · exact ⟨Sum.inr ⟨q, zero_lt_one.trans_le (not_lt.1 h)⟩, hq, rfl⟩
  preimage_region := by
    ext (z | z)
    · simp
    · simp
  isClosed_copies := ⟨Topology.IsClosedEmbedding.inl.isClosedMap _
      ((isClosed_part isClosed_Icc).preimage continuous_subtype_val),
    Topology.IsClosedEmbedding.inr.isClosedMap _
      ((isClosed_part isClosed_Icc).preimage continuous_subtype_val)⟩
  disjoint_copies := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, h⟩
    exact Sum.inr_ne_inl h
  bijOn_copyA := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz, fun h => (show ((z : plane) : ℂ).re < 1 from z.2).ne h⟩
    · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
      exact congrArg Sum.inl (Subtype.ext h)
    · rintro q ⟨hq, hq'⟩
      exact ⟨Sum.inl ⟨q, lt_of_le_of_ne hq.2 hq'⟩, ⟨_, hq, rfl⟩, rfl⟩
  bijOn_copyB := by
    refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨hz, fun h => (show 0 < ((z : plane) : ℂ).re from z.2).ne' h⟩
    · rintro _ ⟨z, -, rfl⟩ _ ⟨w, -, rfl⟩ h
      exact congrArg Sum.inr (Subtype.ext h)
    · rintro q ⟨hq, hq'⟩
      exact ⟨Sum.inr ⟨q, lt_of_le_of_ne hq.1 (Ne.symm hq')⟩, ⟨_, hq, rfl⟩, rfl⟩
  range_lower := by
    refine congrArg range (funext fun _ => Set.ext ?_)
    rintro (z | z)
    · simp
    · refine iff_of_false (fun ⟨_, _, h⟩ => Sum.inl_ne_inr h) fun ⟨h, h'⟩ => h' ⟨z, ?_, rfl⟩
      exact ⟨le_of_lt z.2, (re_lt_of_mem_circle h).le⟩
  range_upper := by
    refine congrArg range (funext fun _ => Set.ext ?_)
    rintro (z | z)
    · refine iff_of_false (fun ⟨_, _, h⟩ => Sum.inr_ne_inl h) fun ⟨h, h'⟩ => h' ⟨z, ?_, rfl⟩
      exact ⟨(re_pos_of_mem_circle h).le, le_of_lt z.2⟩
    · simp

/-- The two circles cross, but only in the strip. -/
theorem circles_cross : (circleAbout (-(1 / 4)) ∩ circleAbout (5 / 4)).Nonempty ∧
    circleAbout (-(1 / 4)) ∩ circleAbout (5 / 4) ⊆ part (Icc 0 1) := by
  refine ⟨⟨⟨⟨1 / 2, √7 / 4⟩, ?_⟩, ?_, ?_⟩, fun z hz =>
    ⟨(re_pos_of_mem_circle hz.2).le, (re_lt_of_mem_circle hz.1).le⟩⟩
  · have h7 : √7 / 4 ≠ 0 := by positivity
    rintro (h | h)
    · exact h7 (by simpa using congrArg Complex.im h)
    · exact h7 (by simpa using congrArg Complex.im h)
  · show dist (⟨1 / 2, √7 / 4⟩ : ℂ) (-(1 / 4)) = 1
    rw [Complex.dist_eq_re_im, Real.sqrt_eq_one]
    norm_num [div_pow]
  · show dist (⟨1 / 2, √7 / 4⟩ : ℂ) (5 / 4) = 1
    rw [Complex.dist_eq_re_im, Real.sqrt_eq_one]
    norm_num [div_pow]

/-- So the decomposed diagram has none. -/
theorem strip_crossings : (⋃ _ : Unit, (Sum.inl '' (Subtype.val ⁻¹' circleAbout (-(1 / 4))) :
      Set (leftPart ⊕ rightPart))) ∩
    ⋃ _ : Unit, (Sum.inr '' (Subtype.val ⁻¹' circleAbout (5 / 4)) : Set (leftPart ⊕ rightPart)) =
      ∅ := by
  refine Set.eq_empty_of_forall_notMem fun z hz => ?_
  have h := (bijOn_crossings strip).mapsTo hz
  rw [iUnion_const, iUnion_const] at h
  exact h.2 (circles_cross.2 h.1)

/-- The edges of the strip cannot change places: the upper circle meets the right edge. -/
theorem edgeA_ne (Q : DecomposedDiagram (fun _ : Unit => circleAbout (-(1 / 4)))
    (fun _ : Unit => circleAbout (5 / 4)) α' β') : Q.edgeA ≠ part {1} := fun h => by
  have hp : (⟨1, √15 / 4⟩ : ℂ) ∈ plane := by
    have h15 : √15 / 4 ≠ 0 := by positivity
    rintro (h | h)
    · exact h15 (by simpa using congrArg Complex.im h)
    · exact h15 (by simpa using congrArg Complex.im h)
  have hβ : (⟨_, hp⟩ : plane) ∈ circleAbout (5 / 4) := by
    show dist (⟨1, √15 / 4⟩ : ℂ) (5 / 4) = 1
    rw [Complex.dist_eq_re_im, Real.sqrt_eq_one]
    norm_num [div_pow]
  exact Set.disjoint_left.1 (Q.disjoint_upper ()) hβ (h ▸ rfl)

/-! ### The theorems for the plane and for closed surfaces -/

/-- In the plane the region is the closure of its interior. -/
theorem closure_interior_region_plane :
    ∀ Q : DecomposedDiagram (S := ℂ) (S' := ℂ) (ι := Empty) (ι' := Empty) Empty.elim Empty.elim
      Empty.elim Empty.elim, closure (interior Q.region) = Q.region :=
  closure_interior_region

/-- A region of the plane with edges of one kind only is compact. -/
theorem isCompact_region_plane :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      (Q : DecomposedDiagram (S := ℂ) (S' := X) (ι := Empty) (ι' := Empty) Empty.elim Empty.elim
        Empty.elim Empty.elim), Q.edgeB = ∅ → IsCompact Q.region := fun _ _ _ _ Q h =>
  isCompact_of_disjoint Q Q.isSubsurface.1 (by simp) subset_rfl (.inr (h ▸ disjoint_empty _))

/-- The lift of the unit circle as a lower circle is compact. -/
theorem isCompact_lower_circle :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] (A : Set X)
      (_ : DecomposedDiagram (fun _ : Unit => Metric.sphere (0 : ℂ) 1) (fun _ : Unit => ∅)
        (fun _ : Unit => A) fun _ : Unit => ∅), IsCompact A := fun X _ _ _ A Q => by
  have h := isCompact_lower Q (by rw [iUnion_const]; exact isCompact_sphere 0 1)
  rwa [iUnion_const] at h

/-- Two circles that cross only in the region have disjoint lifts. -/
theorem disjoint_circles :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] (A B : Set X)
      (Q : DecomposedDiagram (fun _ : Unit => Metric.sphere (0 : ℂ) 1)
        (fun _ : Unit => Metric.sphere (1 : ℂ) (1 / 2)) (fun _ : Unit => A) fun _ : Unit => B),
      Q.region = Metric.closedBall 1 1 → Disjoint A B := fun X _ _ _ A B Q hr => by
  refine Set.disjoint_left.2 fun z hA hB => ?_
  have h := (bijOn_crossings Q).mapsTo ⟨mem_iUnion.2 ⟨(), hA⟩, mem_iUnion.2 ⟨(), hB⟩⟩
  rw [iUnion_const, iUnion_const, hr] at h
  exact h.2 (Metric.mem_closedBall.2 ((Metric.mem_sphere.1 h.1.2).trans_le (by norm_num)))

/-- Of a region with interior on a closed surface there are two copies. -/
theorem not_injective_closed :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      (Q : DecomposedDiagram (S := X) (S' := X) (ι := Empty) (ι' := Empty) Empty.elim Empty.elim
        Empty.elim Empty.elim), (interior Q.region).Nonempty → ¬ Function.Injective Q.proj :=
  fun _ _ _ _ _ => not_injective

/-! ### The empty region -/

/-- A diagram is its own decomposed diagram for the empty region. -/
def ofEmpty (α β : ι → Set S) : DecomposedDiagram α β α β where
  region := ∅
  edgeA := ∅
  edgeB := ∅
  copyA := ∅
  copyB := ∅
  proj := id
  isSubsurface := ⟨isClosed_empty, by simp⟩
  frontier_region := by simp
  isClosed_edges := ⟨isClosed_empty, isClosed_empty⟩
  disjoint_edges := disjoint_empty _
  hasCorners := ⟨∅, finite_empty, by simp, by simp⟩
  disjoint_lower _ := disjoint_empty _
  disjoint_upper _ := disjoint_empty _
  isLocalDiffeomorph := (Diffeomorph.refl 𝓘(ℂ) S ω).isLocalDiffeomorph
  bijOn_outside := by simpa using bijOn_id univ
  preimage_region := by simp
  isClosed_copies := ⟨isClosed_empty, isClosed_empty⟩
  disjoint_copies := disjoint_empty _
  bijOn_copyA := by simp
  bijOn_copyB := by simp
  range_lower := by simp
  range_upper := by simp

/-- For the empty region the projection is a biholomorphism that carries the curves. -/
theorem exists_diffeomorph_of_region_eq_empty (Q : DecomposedDiagram α β α' β')
    (h : Q.region = ∅) : ∃ e : S' ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ S, ⇑e = Q.proj ∧
      (range α' = range fun i => e ⁻¹' α i) ∧ range β' = range fun i => e ⁻¹' β i := by
  have hA : Q.edgeA ∪ Q.edgeB = ∅ := by rw [← Q.frontier_region, h, frontier_empty]
  obtain ⟨hA, hB⟩ := union_empty_iff.1 hA
  obtain ⟨e, he, -, -, hα, hβ⟩ := exists_diffeomorph Q (ofEmpty α β) h.symm hA.symm hB.symm
  exact ⟨e, he, hα, hβ⟩

/-- A decomposed diagram of the plane with the empty region lies on the plane: the disc, which is
homeomorphic to it, does not occur. -/
theorem nonempty_diffeomorph_plane :
    ∀ (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
      (Q : DecomposedDiagram (S := ℂ) (S' := X) (ι := Empty) (ι' := Empty) Empty.elim Empty.elim
        Empty.elim Empty.elim), Q.region = ∅ → Nonempty (X ≃ₘ^ω⟮𝓘(ℂ), 𝓘(ℂ)⟯ ℂ) :=
  fun _ _ _ _ Q h => ⟨(exists_diffeomorph_of_region_eq_empty Q h).choose⟩

end

end FurtherNotions.DecomposedDiagramSanity
