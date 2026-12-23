/-
The region of the surface between the curves of a handle slide.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoves
import Canon.Lemmas.Manifold3.HandlebodyInterior
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected

/-!
# The region of a handle slide

The curve that a handle slide takes away, the curve that it puts in its place and the curve over
which it slides bound a region of the surface, the pair of pants between them.  So these three
curves cut the surface, whatever its genus.

## Main results

* `Trisection.exists_region_of_isHandleSlide`: the three curves are the frontier of a region.
* `Trisection.not_isPreconnected_of_isHandleSlide`: their complement is not connected.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff symmDiff

noncomputable section

namespace Trisection

/-- A map that is a local homeomorphism at the points of a compact set and injective on this set
carries its interior to the interior of its image. -/
theorem interior_image_of_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    {f : X → Y} {K : Set X} (hK : IsCompact K) (hf : IsLocalHomeomorphOn f K) (hinj : InjOn f K) :
    interior (f '' K) = f '' interior K := by
  obtain ⟨O, hO, hOi⟩ := hinj.exists_mem_nhdsSet hK (fun x hx => hf.continuousAt hx) fun x hx => by
    obtain ⟨e, he, rfl⟩ := hf x hx
    exact ⟨e.source, e.open_source.mem_nhds he, e.injOn⟩
  have hO' : ∀ x ∈ K, O ∈ 𝓝 x := mem_nhdsSet_iff_forall.1 hO
  refine Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
  · obtain ⟨x, hx, rfl⟩ := interior_subset hy
    refine ⟨x, mem_interior_iff_mem_nhds.2 ?_, rfl⟩
    have h := mem_interior_iff_mem_nhds.1 hy
    rw [← hf.map_nhds_eq hx] at h
    filter_upwards [h, hO' x hx] with z hz hzO
    obtain ⟨w, hw, e⟩ := hz
    exact hOi (mem_of_mem_nhds (hO' w hw)) hzO e ▸ hw
  · obtain ⟨x, hx, rfl⟩ := hy
    rw [mem_interior_iff_mem_nhds, ← hf.map_nhds_eq (interior_subset hx)]
    exact image_mem_map (mem_interior_iff_mem_nhds.1 hx)

/-- The curve that a handle slide takes away, the curve that it puts in its place and the curve
over which it slides are together the frontier of a region of the surface. -/
theorem exists_region_of_isHandleSlide {T T' : Diagram} (h : IsHandleSlide T T') :
    ∃ (hs : T'.surface = T.surface) (c : Fin 3) (j : Fin T.genus) (Q : Set T.surface.carrier),
      range (T.curve c j) ⊆ T'.systemOn hs c ∧
      frontier Q = T.system c ∆ T'.systemOn hs c ∪ range (T.curve c j) ∧
      IsConnected (interior Q) ∧ closure (interior Q) = Q := by
  obtain ⟨hs, c, i, j, P, hij, -, hP, hinj, hPi, hPj, hdis, hsys⟩ := h
  have hK := Manifold3.isCompact_discWithHoles 2
  have hloc := hP.isLocalHomeomorphOn
  have hcon : ContinuousOn P (Manifold3.discWithHoles 2) := fun x hx =>
    (hloc.continuousAt hx).continuousWithinAt
  have hint := interior_image_of_injOn hK hloc hinj
  have hcl : IsClosed (P '' Manifold3.discWithHoles 2) := (hK.image_of_continuousOn hcon).isClosed
  obtain ⟨h0, h1, h3⟩ := HandleCalculus.DiagramMoves.sphere_subset_discWithHoles_two
  have hfr : frontier (P '' Manifold3.discWithHoles 2) =
      range (T.curve c i) ∪ range (T.curve c j) ∪ P '' sphere 0 3 := by
    rw [hcl.frontier_eq, hint, ← hinj.image_sdiff_subset interior_subset,
      ← (Manifold3.isClosed_discWithHoles 2).frontier_eq, ← hPi, ← hPj, ← image_union,
      ← image_union, Manifold3.frontier_discWithHoles]
    refine congrArg (P '' ·) (Subset.antisymm ?_ ?_)
    · rintro z ⟨-, h | ⟨k, hk, h⟩⟩
      · exact .inr (by rw [mem_sphere_zero_iff_norm, h]; norm_num)
      · interval_cases k
        · exact .inl (.inl (by simpa using h))
        · exact .inl (.inr (by simpa [dist_eq_norm] using h))
    · rintro z ((h | h) | h)
      · exact ⟨h0 h, .inr ⟨0, two_pos, by simpa using h⟩⟩
      · exact ⟨h1 h, .inr ⟨1, one_lt_two, by simpa [dist_eq_norm] using h⟩⟩
      · exact ⟨h3 h, .inl (by rw [mem_sphere_zero_iff_norm.1 h]; norm_num)⟩
  have hN : Disjoint (P '' sphere 0 3) (T.system c) := by
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hx
    have hz' := mem_sphere_zero_iff_norm.1 hz
    obtain ⟨l, hl⟩ := mem_iUnion.1 hx
    by_cases hli : l = i
    · rw [hli, ← hPi, hinj.mem_image_iff h0 (h3 hz), mem_sphere_zero_iff_norm] at hl
      linarith
    by_cases hlj : l = j
    · rw [hlj, ← hPj, hinj.mem_image_iff h1 (h3 hz), mem_sphere_iff_norm] at hl
      have := norm_sub_norm_le z 1
      rw [norm_one] at this
      linarith
    exact disjoint_left.1 (hdis l hli hlj) (mem_image_of_mem P (h3 hz)) hl
  refine ⟨hs, c, j, P '' Manifold3.discWithHoles 2, ?_, ?_, ?_, ?_⟩
  · rw [hsys]
    exact fun x hx => .inl (mem_iUnion₂.2 ⟨j, Ne.symm hij, hx⟩)
  · rw [hfr, hsys]
    ext x
    simp only [mem_union, mem_symmDiff]
    constructor
    · rintro ((hx | hx) | hx)
      · by_cases hj : x ∈ range (T.curve c j)
        · exact .inr hj
        refine .inl (.inl ⟨mem_iUnion.2 ⟨i, hx⟩, ?_⟩)
        rintro (h | h)
        · obtain ⟨l, hl, h⟩ := mem_iUnion₂.1 h
          exact disjoint_left.1 (T.disjoint c hl) h hx
        · exact disjoint_left.1 hN h (mem_iUnion.2 ⟨i, hx⟩)
      · exact .inr hx
      · exact .inl (.inr ⟨.inr hx, disjoint_left.1 hN hx⟩)
    · rintro ((⟨hx, hx'⟩ | ⟨hx | hx, hx'⟩) | hx)
      · obtain ⟨l, hl⟩ := mem_iUnion.1 hx
        by_cases hli : l = i
        · exact .inl (.inl (hli ▸ hl))
        · exact absurd (.inl (mem_iUnion₂.2 ⟨l, hli, hl⟩)) hx'
      · obtain ⟨l, -, h⟩ := mem_iUnion₂.1 hx
        exact absurd (mem_iUnion.2 ⟨l, h⟩) hx'
      · exact .inr hx
      · exact .inl (.inr hx)
  · rw [hint]
    refine IsConnected.image ⟨?_, Manifold3.isPreconnected_interior_discWithHoles 2⟩ _
      (hcon.mono interior_subset)
    refine closure_nonempty_iff.1 ?_
    rw [Manifold3.closure_interior_discWithHoles]
    exact ⟨3, h3 (by simp)⟩
  · refine (closure_minimal interior_subset hcl).antisymm ?_
    rw [hint]
    conv_lhs => rw [← Manifold3.closure_interior_discWithHoles 2]
    exact ContinuousOn.image_closure (by rwa [Manifold3.closure_interior_discWithHoles])

/-- The curve that a handle slide takes away, the curve that it puts in its place and the curve
over which it slides cut the surface. -/
theorem not_isPreconnected_of_isHandleSlide {T T' : Diagram} (h : IsHandleSlide T T') :
    ∃ (hs : T'.surface = T.surface) (c : Fin 3) (j : Fin T.genus),
      range (T.curve c j) ⊆ T'.systemOn hs c ∧
      ¬ IsPreconnected (T.system c ∆ T'.systemOn hs c ∪ range (T.curve c j))ᶜ := by
  obtain ⟨hs, c, j, Q, hj, hQ, hi, hcl⟩ := exists_region_of_isHandleSlide h
  refine ⟨hs, c, j, hj, fun hp => ?_⟩
  rw [← hQ] at hp
  have hQc : IsClosed Q := hcl ▸ isClosed_closure
  have hcov : (frontier Q)ᶜ ⊆ interior Q ∪ Qᶜ := fun x hx => by
    by_contra hn
    rw [mem_union, not_or, notMem_compl_iff] at hn
    exact hx (hQc.frontier_eq ▸ ⟨hn.2, hn.1⟩)
  obtain ⟨x, hx⟩ := hi.nonempty
  have hne : (Qᶜ).Nonempty := by
    rw [nonempty_compl]
    rintro rfl
    rw [frontier_univ] at hQ
    exact (hQ.symm.subset (.inr (mem_range_self (1 : Circle)))).elim
  obtain ⟨y, hy⟩ := hne
  obtain ⟨z, -, hz, hz'⟩ := hp _ _ isOpen_interior hQc.isOpen_compl hcov
    ⟨x, fun h => h.2 hx, hx⟩ ⟨y, fun h => hy (hQc.frontier_subset h), hy⟩
  exact hz' (interior_subset hz)

end Trisection
