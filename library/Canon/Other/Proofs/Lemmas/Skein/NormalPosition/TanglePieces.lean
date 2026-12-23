import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceRotation
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.TangleTransverse
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# Diagrams without back pieces are normal

An embedded diagram transverse to the edges whose loops meet the edges has, after a change of its
heights away from the ends, inverse images consisting of arcs in the pieces of a cutting into
triangles. An arc with both ends on one edge lies over a back piece. So without back pieces the
diagram is in normal position.

## Main results

* `Canon.SurfaceGluing.exists_isNormal_of_forall_not_isBackPiece`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.SurfaceGluing

open Skein IdealTriangulation

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : IdealTriangulation S}
  {Tp : ∀ k, IdealTriangulation (G.piece k)} {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges}

/-- A path in a piece that runs inside over one face between points of edges of the piece gives,
in the coordinates of the face, a path between sides, turned into these edges in cyclic order. -/
lemma exists_triangle_path_of_lift (htri : ∀ k, (G.piece k).IsIdealTriangle)
    (hG : G.IsCompatible T Tp π) {k : Fin G.numPieces} {a : ℝ → (G.piece k).punctured}
    (ha : ContinuousOn a (Icc 0 1))
    (hoff : ∀ u ∈ Ioo (0 : ℝ) 1, (G.proj k (a u) : S.carrier) ∉ T.skeleton)
    {e : Bool → Fin (Tp k).numEdges}
    (hend : ∀ b, (a (endTime b) : (G.piece k).carrier) ∈ ((Tp k).edge (e b)).inner) :
    ∃ (f : Fin T.numFaces) (z : ℝ → EuclideanPlane) (m : Bool → Fin 3),
      ContinuousOn z (Icc 0 1) ∧ MapsTo z (Ioo 0 1) stdTriangleInterior ∧
      (∀ u ∈ Icc (0 : ℝ) 1, T.face f (z u) = G.proj k (a u)) ∧
      (∀ b, z (endTime b) ∈ stdTriangleSide (m b)) ∧
      ∀ f₀, ∃ d, ∀ b, e b = (Tp k).side f₀ (m b + d) := by
  classical
  have hpc : ContinuousOn (fun u => (G.proj k (a u) : S.carrier)) (Icc 0 1) :=
    (continuous_subtype_val.comp (G.proj_contMDiff k).continuous).comp_continuousOn ha
  obtain ⟨f, hf⟩ := T.exists_subset_openFace
    (isPreconnected_Ioo.image _ (hpc.mono Ioo_subset_Icc_self))
    ((nonempty_Ioo.2 zero_lt_one).image _) (disjoint_left.2 fun _ ⟨u, hu, he⟩ => he ▸ hoff u hu)
  have hface : ∀ u ∈ Ioo (0 : ℝ) 1, (G.proj k (a u) : S.carrier) ∈ T.openFace f := fun u hu =>
    hf ⟨u, hu, rfl⟩
  obtain ⟨K, ψ', E', hK⟩ := exists_pieces_over_faces htri hG
  obtain ⟨hψc, hψ, hside, hcyc⟩ := hK f
  set ψ := ψ' f
  set E := E' f
  obtain rfl : k = K f := by
    obtain ⟨w, hw, hwa⟩ := hface (1 / 2) ⟨by norm_num, by norm_num⟩
    have hwt := stdTriangleInterior_subset_truncatedTriangle hw
    refine (congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨K f, ψ w⟩) (y := ⟨k, a (1 / 2)⟩)
      (Subtype.ext ((hψ w hwt).trans hwa)) (mem_offCut_of_notMem_skeleton hG ?_))).symm
    show (G.proj (K f) (ψ w) : S.carrier) ∉ T.skeleton
    rw [hψ w hwt]
    exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨w, hw, rfl⟩
  -- the part of the triangle over the path, and its lift
  set Z := stdTriangle ∩ T.face f ⁻¹' ((fun u => (G.proj (K f) (a u) : S.carrier)) '' Icc 0 1)
  have hZt : Z ⊆ truncatedTriangle := fun z ⟨hz, u, _, hu⟩ =>
    ⟨hz, fun hv => (G.proj (K f) (a u)).2 (show (G.proj (K f) (a u) : S.carrier) ∈ S.marked from
      (show (G.proj (K f) (a u) : S.carrier) = _ from hu).symm ▸
        (T.face_mem_marked_iff hz).2 hv)⟩
  have hZc : IsCompact Z := isCompact_stdTriangle.of_isClosed_subset
    ((T.face_continuousOn f).preimage_isClosed_of_isClosed isCompact_stdTriangle.isClosed
      (isCompact_Icc.image_of_continuousOn hpc).isClosed) inter_subset_left
  have hψi : InjOn ψ Z := (injOn_lift_face hψ E.injective fun m => (hside m).2).mono hZt
  have hmid : ∀ u ∈ Ioo (0 : ℝ) 1, ∃ w ∈ stdTriangleInterior, w ∈ Z ∧ ψ w = a u := fun u hu => by
    obtain ⟨w, hw, hwa⟩ := hface u hu
    have hwt := stdTriangleInterior_subset_truncatedTriangle hw
    refine ⟨w, hw, ⟨stdTriangleInterior_subset hw, u, Ioo_subset_Icc_self hu, hwa.symm⟩, ?_⟩
    refine eq_of_proj_eq_same (Subtype.ext ((hψ w hwt).trans hwa))
      (mem_offCut_of_notMem_skeleton hG ?_)
    rw [hψ w hwt]
    exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨w, hw, rfl⟩
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, a u ∈ ψ '' Z := fun u hu =>
    closure_minimal (s := a '' Ioo 0 1) (t := ψ '' Z)
      (fun _ ⟨v, hv, he⟩ => he ▸ (hmid v hv).elim fun w hw => ⟨w, hw.2.1, hw.2.2⟩)
      (hZc.image_of_continuousOn (hψc.mono hZt)).isClosed
      (((ha u hu).mono Ioo_subset_Icc_self).mem_closure_image
        (by rwa [closure_Ioo zero_ne_one]))
  set z : ℝ → EuclideanPlane := fun u => invFunOn ψ Z (a u)
  have hz : ∀ u ∈ Icc (0 : ℝ) 1, z u ∈ Z ∧ ψ (z u) = a u := fun u hu =>
    ⟨invFunOn_mem (hmem u hu), invFunOn_eq (hmem u hu)⟩
  refine ⟨f, z, fun b => E.symm (e b), (continuousOn_invFunOn hZc (hψc.mono hZt) hψi).comp ha hmem,
    fun u hu => ?_, fun u hu => ?_, fun b => ?_, fun f₀ => ?_⟩
  · obtain ⟨w, hw, hwZ, hwa⟩ := hmid u hu
    obtain ⟨h1, h2⟩ := hz u (Ioo_subset_Icc_self hu)
    rwa [hψi h1 hwZ (h2.trans hwa.symm)]
  · rw [← hψ _ (hZt (hz u hu).1), (hz u hu).2]
  · obtain ⟨h1, h2⟩ := hz _ (endTime_mem b)
    rcases mem_stdTriangle_cases h1.1 with hc | ⟨n, hn⟩ | ⟨n, hn⟩
    · have hs := (T.disjoint_openFace_skeleton f).notMem_of_mem_left
        (mem_image_of_mem (T.face f) hc)
      rw [← hψ _ (hZt h1), h2] at hs
      exact absurd (show _ ∈ T.skeleton from
        .inr (mem_iUnion.2 ⟨_, proj_mem_inner hG (hend b)⟩)) hs
    · obtain rfl : n = E.symm (e b) := E.eq_symm_apply.2 (by
        by_contra hne
        exact ((Tp (K f)).edge_disjoint hne).notMem_of_mem_left (h2 ▸ (hside n).2 _ hn) (hend b))
      exact hn
    · exact absurd ⟨n, hn.symm⟩ (hZt h1).2
  · obtain ⟨d, hd⟩ := hcyc f₀
    exact ⟨d, fun b => (E.apply_symm_apply _).symm.trans (hd _)⟩

/-- An embedded diagram transverse to the edges, whose loops meet the edges and which has no back
piece, is in normal position after a change of its heights away from the ends. -/
theorem exists_isNormal_of_forall_not_isBackPiece {α : Tangle S.punctured}
    (htri : ∀ k, (G.piece k).IsIdealTriangle) (hG : G.IsCompatible T Tp π)
    (h : T.IsTransverseTangle α) (hd : α.IsEmbeddedDiagram)
    (hloop : ∀ l, ∃ t, α.strandShadow (.inl l) t ∈ T.skeleton)
    (hback : ∀ c a b p z, ¬ T.IsBackPiece α c a b p z) :
    ∃ H : α.Heights, (∀ p : α.End, H.arcHeight p.1 (endTime p.2) = (α.endPoint p).height) ∧
      ∃ β, G.IsNormal Tp (H.tangle hd.isVertical) β := by
  classical
  obtain ⟨bd⟩ := T.exists_edgeBands
  obtain ⟨H, hH, hadm⟩ := h.exists_heights bd hd
  refine ⟨H, hH, ?_⟩
  set α' := H.tangle hd.isVertical
  have hpos : ∀ c t, (strandPos α' c t : S.carrier) = α.strandShadow c t := fun c t => by
    cases c <;> rfl
  have hcuts : ∀ x : S.punctured, (∀ d, x ∉ (bd.levelBand d).strip 0 0) → x ∈ G.offCut :=
    fun x hx c hc => by
      obtain ⟨i, hi⟩ := hG.2.2 c
      exact hx ⟨i, show (T.edge i).inner ⊆ S.interior from hi ▸ G.cutArc_isInterior c⟩
        ((bd.strip_levelBand _).symm ▸ show (x : S.carrier) ∈ (T.edge i).inner from hi ▸ hc)
  have hbreak : ∀ c, ∀ t ∈ times c, α.strandShadow c t ∈ T.skeleton →
      t ∈ cutBreaks G α' c := by
    intro c t ht hs
    rcases hs with hm | hE
    · exact absurd hm (strandShadow_notMem_marked c t)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hE
    rcases (T.edge i).isInterior_or_isBoundary with hint | hb
    · obtain ⟨c', hc'⟩ := exists_cut htri hG hint
      exact .inl ⟨ht, fun hoff => hoff c' (hc'.symm ▸ (hpos c t).symm ▸ hi)⟩
    rcases c with l | l
    · exact absurd (hb hi) ((𝓡∂ 2).disjoint_interior_boundary.notMem_of_mem_left
        ((𝓡∂ 2).isInteriorPoint_iff_isInteriorPoint_val.1 (α.isTangleBand.loop_interior l t)))
    · obtain ⟨b, rfl⟩ := α.mem_endTimes_of_boundary l ht
        ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hb hi))
      exact .inr (show endTime b ∈ ({0, 1} : Set ℝ) by cases b <;> simp [endTime])
  obtain ⟨β, hβ, hβl, hβa⟩ := exists_segmentPreimage_of_isAdmissible
    bd.pairwise_disjoint_levelBand hcuts
    (fun k x y hs hp hc => hG.eq_of_sameBoundaryEdge hs hp hc) hadm
  have hK := isBreaks_cutBreaks bd.pairwise_disjoint_levelBand hcuts hadm
  refine ⟨β, hβ, H.isEmbeddedDiagram_tangle hd, hβl fun l => ?_, fun k i heq => ?_⟩
  · obtain ⟨t, ht⟩ := hloop l
    exact ⟨t, hbreak (.inl l) t trivial ht⟩
  obtain ⟨j, hj⟩ := hβa k i
  set a := fun u => ((β k).arc i u).proj.1
  have hat : ∀ u ∈ Icc (0 : ℝ) 1,
      (G.proj k (a u) : S.carrier) = α.strandShadow j.strand (j.time u) := fun u hu => by
    rw [← hpos]
    exact congrArg (fun p : FramedPoint S.punctured => (p.proj.1 : S.carrier)) (hj u hu)
  obtain ⟨hstop, hlt, -, hle⟩ := j.stop_spec hK
  have hoff : ∀ u ∈ Ioo (0 : ℝ) 1, (G.proj k (a u) : S.carrier) ∉ T.skeleton := fun u hu hs =>
    j.time_notMem hK hu (hbreak _ _
      (j.Icc_subset_times hK (j.time_mem_Icc hK (Ioo_subset_Icc_self hu)))
      (hat u (Ioo_subset_Icc_self hu) ▸ hs))
  have hac : ContinuousOn a (Icc 0 1) :=
    continuous_fst.comp_continuousOn ((β k).contMDiffOn_arcCurve i).continuousOn
  obtain ⟨f, z, m, hzc, hzi, hzf, hzs, hzm⟩ := exists_triangle_path_of_lift htri hG hac hoff
    (e := fun _ => (Tp k).endEdge (β k) (i, false)) fun b => by
      cases b
      · exact (Tp k).endOnEdge_endEdge (β k) (i, false)
      · rw [heq]; exact (Tp k).endOnEdge_endEdge (β k) (i, true)
  obtain ⟨hF, hinj⟩ := (htri k).numFaces_eq_one_and_side_injective (Tp k)
  obtain ⟨d, hd⟩ := hzm ⟨0, by omega⟩
  have hm : m true = m false :=
    add_right_cancel (hinj _ ((hd true).symm.trans (hd false)))
  -- back in the times of the strand
  set τ : ℝ → ℝ := fun t => (t - j.start) / (j.stop - j.start)
  have hd0 : 0 < j.stop - j.start := sub_pos.2 hlt
  have hτ : ∀ t, j.time (τ t) = t := fun t => by
    simp only [Segment.time, τ]
    field_simp [hd0.ne']
    ring
  have hτI : MapsTo τ (Icc j.start j.stop) (Icc 0 1) := fun t ht =>
    ⟨div_nonneg (sub_nonneg.2 ht.1) hd0.le, (div_le_one hd0).2 (by linarith [ht.2])⟩
  have hτO : MapsTo τ (Ioo j.start j.stop) (Ioo 0 1) := fun t ht =>
    ⟨div_pos (sub_pos.2 ht.1) hd0, (div_lt_one hd0).2 (by linarith [ht.2])⟩
  have hτc : Continuous τ := by fun_prop
  have hface : ∀ t ∈ Icc j.start j.stop, T.face f (z (τ t)) = α.strandShadow j.strand t :=
    fun t ht => (hzf _ (hτI ht)).trans ((hat _ (hτI ht)).trans (by rw [hτ]))
  have hskel : ∀ {t k}, t ∈ Icc j.start j.stop → z (τ t) ∈ stdTriangleSide k →
      α.strandShadow j.strand t ∈ T.skeleton := fun ht hs =>
    hface _ ht ▸ .inr (mem_iUnion.2 ⟨_, (T.face_side f _).mapsTo hs⟩)
  refine hback j.strand j.start j.stop (f, m false) (z ∘ τ) ⟨⟨hlt,
    j.Icc_subset_times hK (left_mem_Icc.2 hlt.le), j.Icc_subset_times hK (right_mem_Icc.2 hlt.le),
    hskel (k := m false) (left_mem_Icc.2 hlt.le) (by simpa [τ, endTime] using hzs false),
    hskel (k := m true) (right_mem_Icc.2 hlt.le) (by simpa [τ, endTime, hd0.ne'] using hzs true),
    hzc.comp hτc.continuousOn hτI, hzi.comp hτO, hface⟩, ?_, ?_⟩
  · simpa [τ, endTime] using hzs false
  · simpa [τ, endTime, hd0.ne', hm] using hzs true

end Canon.SurfaceGluing

end
