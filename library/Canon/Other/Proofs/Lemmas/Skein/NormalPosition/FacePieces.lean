import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.BackPiece

/-!
# The pieces of the strands in the faces

A transverse embedded diagram meets the skeleton at finitely many times of each strand in every
bounded interval. Between two successive ones a strand is a piece in one face, from every crossing
there starts a piece on each side of the edge, and two pieces with a common point are the same.

## Main results

* `Canon.IdealTriangulation.IsTransverseTangle.finite_skeletonTimes`
* `Canon.IdealTriangulation.IsTransverseTangle.exists_piece`
* `Canon.IdealTriangulation.IsTransverseTangle.exists_piece_at_side`
* `Canon.IdealTriangulation.IsTransverseTangle.eq_piece_of_apply_eq`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

open Skein

variable {S : MarkedSurface}

/-- A loop has period one. -/
lemma Skein.Tangle.strandShadow_add_intCast (α : Tangle S.punctured)
    {c : Fin α.numLoops ⊕ Fin α.numArcs} {m : ℤ} (hm : c.isRight → m = 0) (t : ℝ) :
    α.strandShadow c (t + m) = α.strandShadow c t := by
  rcases c with i | i
  · have h := (α.isTangleBand.loops.periodic i).int_mul m t
    rw [mul_one] at h
    show ((α.loop i (t + m)).proj.1 : S.carrier) = (α.loop i t).proj.1
    rw [h]
  · rw [hm rfl, Int.cast_zero, add_zero]

namespace IdealTriangulation

variable {T : IdealTriangulation S} {α : Tangle S.punctured}
  {c d : Fin α.numLoops ⊕ Fin α.numArcs} {f : Fin T.numFaces} {a b : ℝ} {z : ℝ → EuclideanPlane}

/-- A shift by a period keeps the times. -/
lemma add_intCast_mem_times {n l : ℕ} {c : Fin n ⊕ Fin l} {m : ℤ} (hm : c.isRight → m = 0) {t : ℝ}
    (ht : t ∈ times c) : t + m ∈ times c := by
  rcases c with i | i
  · exact mem_univ _
  · rw [hm rfl, Int.cast_zero, add_zero]
    exact ht

/-- A point of an edge and a boundary point: an arc end. -/
lemma eq_endTime_of_isBoundary {t : ℝ} (ht : t ∈ times c) {e : Fin T.numEdges}
    (he : (T.edge e).IsBoundary) (h : α.strandShadow c t ∈ (T.edge e).inner) :
    c.isRight ∧ (t = 0 ∨ t = 1) := by
  have hb : (𝓡∂ 2).IsBoundaryPoint (strandPos α c t) :=
    (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (he h)
  have hn : t ∉ innerTimes c := fun hi => by
    refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_ hb
    rcases c with i | i
    exacts [α.isTangleBand.loop_interior i t, α.isTangleBand.arc_interior i t hi]
  rcases c with i | i
  · exact absurd (mem_univ t) hn
  · exact ⟨rfl, (eq_endpoints_or_mem_Ioo_of_mem_Icc ht).imp id fun h =>
      h.resolve_right hn⟩

/-- The ends of the arcs are on the skeleton. -/
lemma arcEnd_mem_skeleton (i : Fin α.numArcs) (e : Bool) :
    α.strandShadow (.inr i) (endTime e) ∈ T.skeleton :=
  .inr (mem_iUnion.2 (T.exists_edge_of_isBoundaryPoint (α.isTangleBand.end_boundary i e)))

/-- Off the ends of its piece a strand is off the skeleton. -/
lemma IsPiece.notMem_skeleton (h : T.IsPiece α c a b f z) {t : ℝ} (ht : t ∈ Ioo a b) :
    α.strandShadow c t ∉ T.skeleton :=
  (T.disjoint_openFace_skeleton f).notMem_of_mem_left
    ⟨z t, h.mapsTo ht, h.face_eq t (Ioo_subset_Icc_self ht)⟩

/-- A piece stays in the closed triangle. -/
lemma IsPiece.mem_stdTriangle (h : T.IsPiece α c a b f z) {t : ℝ} (ht : t ∈ Icc a b) :
    z t ∈ stdTriangle :=
  closure_minimal ((image_subset_iff.2 h.mapsTo).trans fun _ hw => stdTriangleInterior_subset hw)
    isCompact_stdTriangle.isClosed (((h.continuousOn t ht).mono Ioo_subset_Icc_self
      ).mem_closure_image (by rwa [closure_Ioo h.lt.ne]))

/-- The times of a piece are times of the strand. -/
lemma IsPiece.subset_times (h : T.IsPiece α c a b f z) : Icc a b ⊆ times c :=
  (isPreconnected_times c).ordConnected.out h.left_mem h.right_mem

/-- The ends of a piece are on sides of the triangle, near which it is in their sectors. -/
lemma IsPiece.exists_sides (h : T.IsPiece α c a b f z) :
    ∃ k l, z a ∈ stdTriangleSide k ∧ z b ∈ stdTriangleSide l ∧
      (∀ᶠ t in 𝓝[>] a, α.strandShadow c t ∈ T.face f '' stdTriangleSector k) ∧
      ∀ᶠ t in 𝓝[<] b, α.strandShadow c t ∈ T.face f '' stdTriangleSector l := by
  have key : ∀ {t : ℝ} {l : Filter ℝ}, t ∈ Icc a b → α.strandShadow c t ∈ T.skeleton → l ≤ 𝓝 t →
      Ioo a b ∈ l →
      ∃ k, z t ∈ stdTriangleSide k ∧
        ∀ᶠ s in l, α.strandShadow c s ∈ T.face f '' stdTriangleSector k := by
    intro t l ht hs hl hI
    obtain ⟨e, he⟩ := mem_iUnion.1 (hs.resolve_left (strandShadow_notMem_marked c t))
    rw [← h.face_eq t ht] at he
    obtain ⟨k, hk, -⟩ := T.exists_side_of_face_mem_inner (h.mem_stdTriangle ht) he
    have h1 : Tendsto z l (𝓝 (z t)) := (h.continuousOn t ht).mono_left
      (le_inf hl (le_principal_iff.2 (mem_of_superset hI Ioo_subset_Icc_self)))
    refine ⟨k, hk, ?_⟩
    filter_upwards [h1.eventually (eventually_mem_stdTriangleSector hk), hI] with s hs hs'
    exact ⟨z s, hs (h.mapsTo hs'), h.face_eq s (Ioo_subset_Icc_self hs')⟩
  obtain ⟨k, hk, hk'⟩ := key (left_mem_Icc.2 h.lt.le) h.left_mem_skeleton nhdsWithin_le_nhds
    (Ioo_mem_nhdsGT h.lt)
  obtain ⟨l, hl, hl'⟩ := key (right_mem_Icc.2 h.lt.le) h.right_mem_skeleton nhdsWithin_le_nhds
    (Ioo_mem_nhdsLT h.lt)
  exact ⟨k, l, hk, hl, hk', hl'⟩

/-- A piece moved by whole periods of a loop is a piece. -/
lemma IsPiece.shift (h : T.IsPiece α c a b f z) {m : ℤ} (hm : c.isRight → m = 0) :
    T.IsPiece α c (a + m) (b + m) f fun t => z (t - m) where
  lt := by linarith [h.lt]
  left_mem := add_intCast_mem_times hm h.left_mem
  right_mem := add_intCast_mem_times hm h.right_mem
  left_mem_skeleton := by
    rw [α.strandShadow_add_intCast hm]
    exact h.left_mem_skeleton
  right_mem_skeleton := by
    rw [α.strandShadow_add_intCast hm]
    exact h.right_mem_skeleton
  continuousOn := h.continuousOn.comp (by fun_prop) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  mapsTo t ht := h.mapsTo ⟨by linarith [ht.1], by linarith [ht.2]⟩
  face_eq t ht := by
    rw [h.face_eq _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
      ← α.strandShadow_add_intCast hm (t - m), sub_add_cancel]

namespace IsTransverseTangle

variable (h : T.IsTransverseTangle α)
include h

/-- Next to a time on the skeleton a strand is off it. -/
lemma eventually_notMem_skeleton {t : ℝ} (ht : t ∈ times c)
    (hs : α.strandShadow c t ∈ T.skeleton) :
    ∀ᶠ u in 𝓝[≠] t, u ∈ times c → α.strandShadow c u ∉ T.skeleton := by
  obtain ⟨e, he⟩ := mem_iUnion.1 (hs.resolve_left (strandShadow_notMem_marked c t))
  have hout : ∀ {q : Fin T.numFaces × Fin 3} {x}, x ∈ T.face q.1 '' stdTriangleSector q.2 →
      x ∉ T.skeleton := fun {q x} ⟨w, hw, e⟩ =>
    (T.disjoint_openFace_skeleton q.1).notMem_of_mem_left ⟨w, hw.1, e⟩
  rcases (T.edge e).isInterior_or_isBoundary with hi | hb
  · obtain ⟨p, q, -, -, -, hl, hr⟩ := h.crossesAt ht hi he
    rw [← nhdsLT_sup_nhdsGT, eventually_sup]
    exact ⟨hl.mono fun u hu _ => hout hu, hr.mono fun u hu _ => hout hu⟩
  · obtain ⟨hc, ht'⟩ := eq_endTime_of_isBoundary ht hb he
    rcases c with i | i
    · simp at hc
    -- next to an end of an arc
    set O : Set S.carrier := (⋃ e' ∈ ({e}ᶜ : Set (Fin T.numEdges)), (T.edge e').image)ᶜ
    have hO : IsOpen O := ((toFinite _).isClosed_biUnion fun e' _ =>
      (isCompact_Icc.image_of_continuousOn (T.edge e').continuousOn).isClosed).isOpen_compl
    have htO : α.strandShadow (.inr i) t ∈ O := by
      intro hm
      obtain ⟨e', he', s, hs, hse⟩ := mem_iUnion₂.1 hm
      have hnm := strandShadow_notMem_marked (.inr i) t
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · exact hnm (hse ▸ (T.edge e').zero_mem)
      · exact hnm (hse ▸ (T.edge e').one_mem)
      · exact disjoint_left.1 (T.edge_disjoint he') ⟨s, hs', hse⟩ he
    have hT : times (n := α.numLoops) (Sum.inr i) = Icc (0 : ℝ) 1 := rfl
    have hnear := eventually_nhdsWithin_iff.1
      (((continuousOn_strandShadow (.inr i)) t ht).eventually_mem (hO.mem_nhds htO))
    filter_upwards [nhdsWithin_le_nhds hnear,
      nhdsWithin_le_nhds ((isOpen_ne (x := if t = 0 then (1 : ℝ) else 0)).mem_nhds
        (by rcases ht' with rfl | rfl <;> norm_num)),
      self_mem_nhdsWithin] with u hu hu1 hut huI hus
    obtain ⟨e', he'⟩ := mem_iUnion.1 (hus.resolve_left (strandShadow_notMem_marked _ u))
    obtain rfl : e' = e := by_contra fun hne => hu huI (mem_iUnion₂.2
      ⟨e', hne, image_mono Ioo_subset_Icc_self he'⟩)
    obtain ⟨-, h0 | h1⟩ := eq_endTime_of_isBoundary huI hb he'
    · rcases ht' with rfl | rfl <;> subst h0 <;> simp at hu1 hut ⊢
    · rcases ht' with rfl | rfl <;> subst h1 <;> simp at hu1 hut ⊢

/-- In a compact interval of times a strand is finitely often on the skeleton. -/
theorem finite_skeletonTimes (c : Fin α.numLoops ⊕ Fin α.numArcs) {u v : ℝ}
    (huv : Icc u v ⊆ times c) :
    (Icc u v ∩ α.strandShadow c ⁻¹' T.skeleton).Finite := by
  have hK : IsCompact (Icc u v ∩ α.strandShadow c ⁻¹' T.skeleton) :=
    isCompact_Icc.of_isClosed_subset (((continuousOn_strandShadow c).mono huv
      ).preimage_isClosed_of_isClosed isClosed_Icc T.isClosed_skeleton) inter_subset_left
  refine hK.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun t ht => ?_)
  obtain ⟨U, hU, htU, hUs⟩ :=
    mem_nhdsWithin.1 (h.eventually_notMem_skeleton (huv ht.1) ht.2)
  refine ⟨U, hU, ?_⟩
  ext u
  constructor
  · rintro ⟨huU, hu⟩
    by_contra hne
    exact hUs ⟨huU, hne⟩ (huv hu.1) hu.2
  · rintro rfl
    exact ⟨htU, ht⟩

/-- A lift near a time on the skeleton runs to one point of the triangle. -/
lemma exists_tendsto_lift {t : ℝ} (ht : t ∈ times c) (hs : α.strandShadow c t ∈ T.skeleton)
    {l : Filter ℝ} [l.NeBot] (hl : l = 𝓝[>] t ∨ l = 𝓝[<] t)
    (hzi : ∀ᶠ s in l, z s ∈ stdTriangleInterior)
    (hzf : ∀ᶠ s in l, T.face f (z s) = α.strandShadow c s)
    (hlim : Tendsto (α.strandShadow c) l (𝓝 (α.strandShadow c t))) : ∃ w, Tendsto z l (𝓝 w) := by
  obtain ⟨e, he⟩ := mem_iUnion.1 (hs.resolve_left (strandShadow_notMem_marked c t))
  have hlim' : Tendsto (fun s => T.face f (z s)) l (𝓝 (α.strandShadow c t)) :=
    hlim.congr' (EventuallyEq.symm hzf)
  rcases (T.edge e).isInterior_or_isBoundary with hi | hb
  · obtain ⟨p, q, -, -, hin, hp, hq⟩ := h.crossesAt ht hi he
    rcases hl with rfl | rfl
    · exact exists_tendsto_side hin hzi hlim' (by
        filter_upwards [hq, hzf] with s hs hs'; rwa [hs'])
    · exact exists_tendsto_side hin hzi hlim' (by
        filter_upwards [hp, hzf] with s hs hs'; rwa [hs'])
  -- over a boundary edge the face has one point
  have hsub : {w ∈ stdTriangle | T.face f w = α.strandShadow c t}.Subsingleton := by
    intro w hw w' hw'
    obtain ⟨k, hk, hke⟩ := T.exists_side_of_face_mem_inner hw.1 (hw.2 ▸ he)
    obtain ⟨k', hk', hke'⟩ := T.exists_side_of_face_mem_inner hw'.1 (hw'.2 ▸ he)
    obtain ⟨r, hr⟩ := ncard_eq_one.1 (T.ncard_boundary e hb)
    have hkk : k = k' := congrArg Prod.snd (((Set.ext_iff.1 hr (f, k)).1 hke).trans
      ((Set.ext_iff.1 hr (f, k')).1 hke').symm)
    exact (T.face_side f k).injOn hk (hkk ▸ hk') (hw.2.trans hw'.2.symm)
  obtain ⟨w₀, hw₀, hc⟩ := isCompact_stdTriangle (f := Filter.map z l)
    (le_principal_iff.2 (hzi.mono fun s hs => stdTriangleInterior_subset hs))
  have hval : ∀ w ∈ stdTriangle, MapClusterPt w l z → T.face f w = α.strandShadow c t := by
    intro w hw hc
    have hzT : ∀ᶠ s in l, z s ∈ stdTriangle := hzi.mono fun s hs => stdTriangleInterior_subset hs
    have hc' : ClusterPt w (Filter.map z l ⊓ 𝓟 stdTriangle) := by
      rwa [inf_eq_left.2 (le_principal_iff.2 hzT : Filter.map z l ≤ 𝓟 stdTriangle)]
    have := hc'.neBot
    exact tendsto_nhds_unique ((T.face_continuousOn f w hw).mono_left
        (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (Tendsto.mono_left (tendsto_map'_iff.2 hlim') (inf_le_right.trans inf_le_left))
  exact ⟨w₀, isCompact_stdTriangle.tendsto_nhds_of_unique_mapClusterPt
    (hzi.mono fun s hs => stdTriangleInterior_subset hs)
    fun w hw hc' => hsub ⟨hw, hval w hw hc'⟩ ⟨hw₀, hval w₀ hw₀ hc⟩⟩

/-- Between successive times on the skeleton a strand is a piece in one face. -/
theorem exists_piece {u v : ℝ} (huv : u < v) (hu : u ∈ times c) (hv : v ∈ times c)
    (hus : α.strandShadow c u ∈ T.skeleton) (hvs : α.strandShadow c v ∈ T.skeleton)
    (hno : ∀ s ∈ Ioo u v, α.strandShadow c s ∉ T.skeleton) :
    ∃ f z, T.IsPiece α c u v f z := by
  have hsub : Icc u v ⊆ times c := (isPreconnected_times c).ordConnected.out hu hv
  have hγ := (continuousOn_strandShadow c).mono hsub
  obtain ⟨f, g, hg, hmem⟩ := T.exists_openTriangle_lift (hγ.mono Ioo_subset_Icc_self) huv hno
  have hlim : ∀ {t : ℝ} {l : Filter ℝ}, t ∈ Icc u v → l ≤ 𝓝 t → Ioo u v ∈ l →
      Tendsto (α.strandShadow c) l (𝓝 (α.strandShadow c t)) := fun {t l} ht hl hI =>
    (hγ t ht).mono_left
      (le_inf hl (le_principal_iff.2 (mem_of_superset hI Ioo_subset_Icc_self)))
  have hIu := Ioo_mem_nhdsGT huv
  have hIv := Ioo_mem_nhdsLT huv
  obtain ⟨w₀, hw₀⟩ := h.exists_tendsto_lift hu hus (.inl rfl)
    (mem_of_superset hIu fun s hs => (hmem s hs).1) (mem_of_superset hIu fun s hs => (hmem s hs).2)
    (hlim (left_mem_Icc.2 huv.le) nhdsWithin_le_nhds hIu)
  obtain ⟨w₁, hw₁⟩ := h.exists_tendsto_lift hv hvs (.inr rfl)
    (mem_of_superset hIv fun s hs => (hmem s hs).1) (mem_of_superset hIv fun s hs => (hmem s hs).2)
    (hlim (right_mem_Icc.2 huv.le) nhdsWithin_le_nhds hIv)
  obtain ⟨z, hz, hzI, -, hzγ⟩ := exists_triangle_lift_Icc hγ huv hg hmem hw₀ hw₁
  exact ⟨f, z, huv, hu, hv, hus, hvs, hz, hzI, hzγ⟩

/-- After a time on the skeleton with a later one a piece starts. -/
lemma exists_piece_right {u v : ℝ} (huv : u < v) (hu : u ∈ times c) (hv : v ∈ times c)
    (hus : α.strandShadow c u ∈ T.skeleton) (hvs : α.strandShadow c v ∈ T.skeleton) :
    ∃ f b z, T.IsPiece α c u b f z := by
  have hsub : Icc u v ⊆ times c := (isPreconnected_times c).ordConnected.out hu hv
  have hfin := (h.finite_skeletonTimes c hsub).subset
    (inter_subset_inter_left _ Ioc_subset_Icc_self)
  obtain ⟨b, ⟨hb, hbs⟩, hmin⟩ := exists_min_image _ id hfin ⟨v, ⟨huv, le_rfl⟩, hvs⟩
  obtain ⟨f, z, hz⟩ := h.exists_piece hb.1 hu (hsub (Ioc_subset_Icc_self hb)) hus hbs
    fun s hs hss => (hmin s ⟨⟨hs.1, hs.2.le.trans hb.2⟩, hss⟩).not_gt hs.2
  exact ⟨f, b, z, hz⟩

/-- Before a time on the skeleton with an earlier one a piece ends. -/
lemma exists_piece_left {u v : ℝ} (huv : u < v) (hu : u ∈ times c) (hv : v ∈ times c)
    (hus : α.strandShadow c u ∈ T.skeleton) (hvs : α.strandShadow c v ∈ T.skeleton) :
    ∃ f a z, T.IsPiece α c a v f z := by
  have hsub : Icc u v ⊆ times c := (isPreconnected_times c).ordConnected.out hu hv
  have hfin := (h.finite_skeletonTimes c hsub).subset
    (inter_subset_inter_left _ Ico_subset_Icc_self)
  obtain ⟨a, ⟨ha, has⟩, hmax⟩ := exists_max_image _ id hfin ⟨u, ⟨le_rfl, huv⟩, hus⟩
  obtain ⟨f, z, hz⟩ := h.exists_piece ha.2 (hsub (Ico_subset_Icc_self ha)) hv has hvs
    fun s hs hss => (hmax s ⟨⟨ha.1.trans hs.1.le, hs.2⟩, hss⟩).not_gt hs.1
  exact ⟨f, a, z, hz⟩

/-- The two sectors at a crossing are those of the two sides of its edge. -/
lemma exists_germ_of_side {t : ℝ} (ht : t ∈ times c) {p : Fin T.numFaces × Fin 3}
    (hi : (T.edge (T.side p.1 p.2)).IsInterior)
    (he : α.strandShadow c t ∈ (T.edge (T.side p.1 p.2)).inner) :
    (∀ᶠ s in 𝓝[<] t, α.strandShadow c s ∈ T.face p.1 '' stdTriangleSector p.2) ∨
      ∀ᶠ s in 𝓝[>] t, α.strandShadow c s ∈ T.face p.1 '' stdTriangleSector p.2 := by
  obtain ⟨q₁, q₂, hne, hq, hqm, hl, hr⟩ := h.crossesAt ht hi he
  have hqe : T.side q₁.1 q₁.2 = T.side p.1 p.2 :=
    by_contra fun hne => disjoint_left.1 (T.edge_disjoint hne) hqm he
  obtain ⟨x, y, -, hset⟩ := ncard_eq_two.1 (T.ncard_interior _ hi)
  rcases (Set.ext_iff.1 hset q₁).1 hqe with e₁ | e₁ <;>
    rcases (Set.ext_iff.1 hset q₂).1 (hq.symm.trans hqe) with e₂ | e₂ <;>
      rcases (Set.ext_iff.1 hset p).1 rfl with e | e <;>
        first
        | exact absurd (e₁.trans e₂.symm) hne
        | exact .inl ((e₁.trans e.symm) ▸ hl)
        | exact .inr ((e₂.trans e.symm) ▸ hr)

/-- At every point of the shadow on a side a piece of that face ends. -/
theorem exists_piece_at_side {t : ℝ} (ht : t ∈ times c) {p : Fin T.numFaces × Fin 3}
    {w : EuclideanPlane} (hw : w ∈ stdTriangleSide p.2)
    (hwt : T.face p.1 w = α.strandShadow c t) :
    ∃ a b z, T.IsPiece α c a b p.1 z ∧ (t = a ∨ t = b) ∧ z t = w := by
  have he : α.strandShadow c t ∈ (T.edge (T.side p.1 p.2)).inner :=
    hwt ▸ (T.face_side p.1 p.2).mapsTo hw
  have hts : α.strandShadow c t ∈ T.skeleton := .inr (mem_iUnion.2 ⟨_, he⟩)
  have hdone : ∀ {a b f z}, T.IsPiece α c a b f z → (t = a ∨ t = b) →
      (∀ k, z t ∈ stdTriangleSide k → (f, k) = p) → f = p.1 ∧ z t = w := by
    intro a b f z hz ht' hk
    obtain ⟨k, l, hk₀, hl₀, -, -⟩ := hz.exists_sides
    obtain ⟨j, hj, hjI⟩ : ∃ j, z t ∈ stdTriangleSide j ∧ t ∈ Icc a b := by
      rcases ht' with rfl | rfl
      exacts [⟨k, hk₀, left_mem_Icc.2 hz.lt.le⟩, ⟨l, hl₀, right_mem_Icc.2 hz.lt.le⟩]
    obtain rfl := hk j hj
    exact ⟨rfl, (T.face_side _ _).injOn hj hw ((hz.face_eq t hjI).trans hwt.symm)⟩
  rcases (T.edge (T.side p.1 p.2)).isInterior_or_isBoundary with hi | hb
  · have hin := mem_innerTimes_of_isInterior ht hi he
    rcases h.exists_germ_of_side ht hi he with hg | hg
    · obtain ⟨u, hu, hut, hus⟩ : ∃ u ∈ times c, u < t ∧ α.strandShadow c u ∈ T.skeleton := by
        rcases c with i | i
        · refine ⟨t + (-1 : ℤ), mem_univ _, by simp, ?_⟩
          rw [α.strandShadow_add_intCast (by simp)]
          exact hts
        · exact ⟨0, left_mem_Icc.2 zero_le_one, hin.1, arcEnd_mem_skeleton i false⟩
      obtain ⟨f, a, z, hz⟩ := h.exists_piece_left hut hu ht hus hts
      obtain ⟨k, l, -, hl, -, hlg⟩ := hz.exists_sides
      obtain ⟨s, hs₁, hs₂⟩ := (hlg.and hg).exists
      obtain ⟨rfl, e⟩ := hdone hz (.inr rfl) fun j hj => by
        obtain rfl : j = l := by_contra fun hne => (disjoint_stdTriangleSide hne
          ).notMem_of_mem_left hj hl
        exact T.eq_of_mem_image_sector hs₁ hs₂
      exact ⟨a, t, z, hz, .inr rfl, e⟩
    · obtain ⟨v, hv, htv, hvs⟩ : ∃ v ∈ times c, t < v ∧ α.strandShadow c v ∈ T.skeleton := by
        rcases c with i | i
        · refine ⟨t + (1 : ℤ), mem_univ _, by simp, ?_⟩
          rw [α.strandShadow_add_intCast (by simp)]
          exact hts
        · exact ⟨1, right_mem_Icc.2 zero_le_one, hin.2, arcEnd_mem_skeleton i true⟩
      obtain ⟨f, b, z, hz⟩ := h.exists_piece_right htv ht hv hts hvs
      obtain ⟨k, l, hk, -, hkg, -⟩ := hz.exists_sides
      obtain ⟨s, hs₁, hs₂⟩ := (hkg.and hg).exists
      obtain ⟨rfl, e⟩ := hdone hz (.inl rfl) fun j hj => by
        obtain rfl : j = k := by_contra fun hne => (disjoint_stdTriangleSide hne
          ).notMem_of_mem_left hj hk
        exact T.eq_of_mem_image_sector hs₁ hs₂
      exact ⟨t, b, z, hz, .inl rfl, e⟩
  · obtain ⟨hc, ht'⟩ := eq_endTime_of_isBoundary ht hb he
    rcases c with i | i
    · simp at hc
    obtain ⟨r, hr⟩ := ncard_eq_one.1 (T.ncard_boundary _ hb)
    have huniq : ∀ {a b f z}, T.IsPiece α (.inr i) a b f z → (t = a ∨ t = b) →
        ∀ j, z t ∈ stdTriangleSide j → (f, j) = p := fun {a b f z} hz hta j hj => by
      have hI : t ∈ Icc a b := by
        rcases hta with rfl | rfl
        exacts [left_mem_Icc.2 hz.lt.le, right_mem_Icc.2 hz.lt.le]
      have hm := (T.face_side f j).mapsTo hj
      rw [hz.face_eq t hI] at hm
      have hje : T.side f j = T.side p.1 p.2 :=
        by_contra fun hne => disjoint_left.1 (T.edge_disjoint hne) hm he
      exact ((Set.ext_iff.1 hr (f, j)).1 hje).trans ((Set.ext_iff.1 hr p).1 rfl).symm
    rcases ht' with rfl | rfl
    · obtain ⟨f, b, z, hz⟩ := h.exists_piece_right zero_lt_one ht (right_mem_Icc.2 zero_le_one) hts
        (arcEnd_mem_skeleton i true)
      obtain ⟨rfl, e⟩ := hdone hz (.inl rfl) (huniq hz (.inl rfl))
      exact ⟨0, b, z, hz, .inl rfl, e⟩
    · obtain ⟨f, a, z, hz⟩ := h.exists_piece_left (c := .inr i) zero_lt_one
        (left_mem_Icc.2 zero_le_one) ht
        (arcEnd_mem_skeleton i false) hts
      obtain ⟨rfl, e⟩ := hdone hz (.inr rfl) (huniq hz (.inr rfl))
      exact ⟨a, 1, z, hz, .inr rfl, e⟩

/-- Two pieces of a strand with a common point of the triangle are one piece. -/
lemma eq_of_common_time {a' b' : ℝ} {v : ℝ → EuclideanPlane} (hz : T.IsPiece α c a b f z)
    (hv : T.IsPiece α c a' b' f v) {x : ℝ} (hx : x ∈ Icc a b) (hx' : x ∈ Icc a' b')
    (e : z x = v x) : a' = a ∧ b' = b ∧ EqOn v z (Icc a b) := by
  have hab : a' = a ∧ b' = b := by
    have hord : ∀ {a b a' b' : ℝ} {z v : ℝ → EuclideanPlane}, T.IsPiece α c a b f z →
        T.IsPiece α c a' b' f v → max a a' < min b b' → a ≤ a' ∧ b' ≤ b :=
      fun {a b a' b' z v} hz hv hlt => by
        refine ⟨le_of_not_gt fun h' => ?_, le_of_not_gt fun h' => ?_⟩
        · exact hv.notMem_skeleton
            ⟨h', (le_max_left _ _).trans_lt (hlt.trans_le (min_le_right _ _))⟩
            hz.left_mem_skeleton
        · exact hv.notMem_skeleton ⟨((le_max_right _ _).trans_lt (hlt.trans_le (min_le_left _ _))),
            h'⟩ hz.right_mem_skeleton
    suffices hlt : max a a' < min b b' by
      obtain ⟨h₁, h₂⟩ := hord hz hv hlt
      obtain ⟨h₃, h₄⟩ := hord hv hz (by rwa [max_comm, min_comm])
      exact ⟨le_antisymm h₃ h₁, le_antisymm h₂ h₄⟩
    by_contra hlt
    rw [not_lt] at hlt
    have hx₀ : x = max a a' := le_antisymm ((le_min hx.2 hx'.2).trans hlt) (max_le hx.1 hx'.1)
    have hx₁ : x = min b b' := le_antisymm (le_min hx.2 hx'.2) (hx₀ ▸ hlt)
    obtain ⟨k, l, hk, hl, hkg, hlg⟩ := hz.exists_sides
    obtain ⟨k', l', hk', hl', hkg', hlg'⟩ := hv.exists_sides
    -- the two pieces meet at a crossing from the two directions
    have key : ∀ {y : ℝ} {j j' : Fin 3}, y ∈ times c → α.strandShadow c y ∈ T.skeleton →
        z x ∈ stdTriangleSide j → z x ∈ stdTriangleSide j' → y ∈ innerTimes c →
        (∀ᶠ s in 𝓝[<] y, α.strandShadow c s ∈ T.face f '' stdTriangleSector j) →
        (∀ᶠ s in 𝓝[>] y, α.strandShadow c s ∈ T.face f '' stdTriangleSector j') → False := by
      intro y j j' hy hys hj hj' hyi hl hr
      obtain rfl : j' = j := by_contra fun hne => (disjoint_stdTriangleSide hne
        ).notMem_of_mem_left hj' hj
      obtain ⟨e', he'⟩ := mem_iUnion.1 (hys.resolve_left (strandShadow_notMem_marked c y))
      have hi : (T.edge e').IsInterior := (T.edge e').isInterior_or_isBoundary.resolve_right
        fun hb => by
          refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 ?_
            ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb he') :
              (𝓡∂ 2).IsBoundaryPoint (strandPos α c y))
          rcases c with i | i
          exacts [α.isTangleBand.loop_interior i y, α.isTangleBand.arc_interior i y hyi]
      obtain ⟨q₁, q₂, hne, -, -, h₁, h₂⟩ := h.crossesAt hy hi he'
      obtain ⟨s, hs, hs'⟩ := (h₁.and hl).exists
      obtain ⟨r, hr', hr''⟩ := (h₂.and hr).exists
      exact hne ((T.eq_of_mem_image_sector (p := q₁) (q := (f, j')) hs hs').trans
        (T.eq_of_mem_image_sector (p := q₂) (q := (f, j')) hr' hr'').symm)
    have hin : ∀ {y a₀ b₀ : ℝ}, a₀ ∈ times c → b₀ ∈ times c → a₀ < y → y < b₀ →
        y ∈ innerTimes c := fun {y a₀ b₀} ha₀ hb₀ h₁ h₂ => by
      rcases c with i | i
      exacts [mem_univ y, ⟨lt_of_le_of_lt ha₀.1 h₁, lt_of_lt_of_le h₂ hb₀.2⟩]
    rcases max_choice a a' with hm | hm <;> rcases min_choice b b' with hn | hn <;>
      rw [hm] at hx₀ <;> rw [hn] at hx₁
    · exact hz.lt.ne (hx₀.symm.trans hx₁)
    · subst hx₁
      obtain rfl := hx₀.symm
      exact key hz.left_mem hz.left_mem_skeleton (e ▸ hl') hk
        (hin hv.left_mem hz.right_mem hv.lt hz.lt) hlg' hkg
    · subst hx₀
      obtain rfl := hx₁.symm
      exact key hz.right_mem hz.right_mem_skeleton hl (e ▸ hk')
        (hin hz.left_mem hv.right_mem hz.lt hv.lt) hlg hkg'
    · exact hv.lt.ne (hx₀.symm.trans hx₁)
  obtain ⟨rfl, rfl⟩ := hab
  have hoo : EqOn v z (Ioo a' b') := fun t ht => T.face_injOn f (hv.mapsTo ht) (hz.mapsTo ht)
    ((hv.face_eq t (Ioo_subset_Icc_self ht)).trans (hz.face_eq t (Ioo_subset_Icc_self ht)).symm)
  exact ⟨rfl, rfl, hoo.of_subset_closure hv.continuousOn hz.continuousOn Ioo_subset_Icc_self
    (closure_Ioo hz.lt.ne).ge⟩

/-- **Pieces of an embedded diagram with a common point agree up to periods.** -/
theorem eq_piece_of_apply_eq (hα : α.IsEmbeddedDiagram) {a' b' : ℝ} {v : ℝ → EuclideanPlane}
    (hz : T.IsPiece α c a b f z) (hv : T.IsPiece α d a' b' f v) {x y : ℝ} (hx : x ∈ Icc a b)
    (hy : y ∈ Icc a' b') (e : z x = v y) :
    c = d ∧ ∃ m : ℤ, a' = a + m ∧ b' = b + m ∧ y = x + m ∧ ∀ t ∈ Icc a b, v (t + m) = z t := by
  have hxy : strandPos α c x = strandPos α d y := by
    refine Subtype.ext ?_
    show α.strandShadow c x = α.strandShadow d y
    rw [← hz.face_eq x hx, ← hv.face_eq y hy, e]
  have hsupp : ∀ {j : Fin α.numLoops ⊕ Fin α.numArcs} {t}, t ∈ times j →
      α.strands j t ∈ α.support := fun {j t} ht => by
    rcases j with i | i
    exacts [.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩),
      .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)]
  have hp : (α.strands c x).proj = (α.strands d y).proj :=
    hα.injOn_fst (mem_image_of_mem _ (hsupp (hz.subset_times hx)))
      (mem_image_of_mem _ (hsupp (hv.subset_times hy))) hxy
  obtain ⟨rfl, m, rfl, hm⟩ :=
    α.isTangle_strands.sameTime_of_proj_eq (hz.subset_times hx) (hv.subset_times hy) hp
  have hv' := hv.shift (m := -m) fun h' => by simp [hm h']
  obtain ⟨h₁, h₂, h₃⟩ := h.eq_of_common_time hz hv' hx
    ⟨by push_cast; linarith [hy.1], by push_cast; linarith [hy.2]⟩
    (by rw [e]; push_cast; rw [sub_neg_eq_add])
  push_cast at h₁ h₂ h₃
  refine ⟨rfl, m, by linarith, by linarith, rfl, fun t ht => ?_⟩
  simpa only [sub_neg_eq_add] using h₃ ht

end IsTransverseTangle

end IdealTriangulation

end Canon

end
