import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeBands
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.EdgeInjective
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceGluing.FaceEdges
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.HitPieces
import Canon.Other.Proofs.Lemmas.Skein.NormalPosition.Basic
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.CutBands
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Preimage
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.NormalMulticurves.VerticalTangle

/-!
# The pieces of a normal link

A vertical tangle over a normal link, with different heights at the crossings, has inverse images
in the pieces of a gluing into triangles compatible with the triangulation. These consist of
vertical arcs between different edges, so the tangle is in normal position and its numbers of
crossings are those of the link.

## Main results

* `Canon.IdealTriangulation.IsTransverseToEdges.isAdmissible`
* `Canon.IdealTriangulation.IsNormal.exists_normalPreimage`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.IdealTriangulation

open Skein

variable {S : MarkedSurface} {T : IdealTriangulation S}

/-- The bands along the interior edges of a triangulation, as level bands. -/
def EdgeBands.levelBand (β : T.EdgeBands) (e : T.InteriorEdge) : LevelBand S.punctured :=
  (β.band e).toLevelBand

/-- Level bands on different interior edges are disjoint. -/
lemma EdgeBands.pairwise_disjoint_levelBand (β : T.EdgeBands) :
    Pairwise (Disjoint on fun e => (β.levelBand e).range) := fun e e' hne => by
  rw [onFun, disjoint_left]
  rintro _ ⟨q, rfl⟩ ⟨q', he⟩
  exact (β.disjoint hne).notMem_of_mem_left (mem_range_self q.swap)
    ⟨q'.swap, congrArg Subtype.val he⟩

/-- The zero line of the level band of an interior edge is that edge. -/
lemma EdgeBands.strip_levelBand (β : T.EdgeBands) (e : T.InteriorEdge) :
    (β.levelBand e).strip 0 0 =
      (Subtype.val : S.punctured → S.carrier) ⁻¹' (T.edge e.1).inner := by
  rw [EdgeBands.levelBand, SideBand.strip_zero, β.side_eq]

variable {L : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ)) (S.punctured × openUnitInterval)}
  {α : Tangle S.punctured}

/-- Vertical loops over a link transverse to the edges, with different heights at the crossings,
are admissible at bands along the edges. -/
theorem IsTransverseToEdges.isAdmissible (h : T.IsTransverseToEdges L) (β : T.EdgeBands)
    (hn : α.numArcs = 0) (hd : α.IsEmbeddedDiagram) (e : Fin α.numLoops ≃ Fin L.numComponents)
    (he : ∀ i t, ((α.loop i t).proj.1 : S.carrier) = surfaceCurve L (e i) t)
    (hh : ∀ i j s t, ((α.loop i s).proj.1 : S.carrier) ∈ T.skeleton →
      ((α.loop j t).proj.1 : S.carrier) ∈ T.skeleton →
      (α.loop i s).height = (α.loop j t).height → i = j ∧ ∃ k : ℤ, t = s + k) :
    IsAdmissible β.levelBand (fun _ => 0) α.strands := by
  intro d
  have hcross : ∀ {x : S.punctured}, x ∈ (β.levelBand d).strip 0 0 →
      (x : S.carrier) ∈ (T.edge d.1).inner := fun hx => by
    rwa [β.strip_levelBand] at hx
  refine ⟨?_, ?_, ?_⟩
  · rintro (i | i) t ht hx
    swap
    · exact (Fin.cast hn i).elim0
    set γ := surfaceCurve L (e i)
    set B := β.band d
    have hin : γ t ∈ (T.edge d.1).inner := by
      show surfaceCurve L (e i) t ∈ _
      rw [← he i t]; exact hcross hx
    have hmem : γ t ∈ range B.toFun := β.inner_subset_range d hin
    have hγ : ContMDiff 𝓘(ℝ) (𝓡∂ 2) 1 γ := (contMDiff_surfaceCurve (e i)).of_le (by simp)
    have hT := h.transverse (e i) t (T.side (β.side d).1 (β.side d).2)
      (by rw [β.side_eq]; exact hin)
    obtain ⟨-, hne⟩ := (B.crossesTransversally_iff (hγ t) hmem).1 hT
    have hc : DifferentiableAt ℝ (fun u => ((β.levelBand d).coords (α.strands (.inl i) u)).1) t :=
      ((β.levelBand d).contDiffAt_coords_comp ((α.isTangle_strands.contMDiffAt (c := .inl i)
        (s := t) trivial)) ((β.levelBand d).strip_subset_range 0 0 hx)).fst.differentiableAt
          (by simp)
    have hev : (fun u => ((β.levelBand d).coords (α.strands (.inl i) u)).1.1) =ᶠ[𝓝 t]
        fun u => ((B.coord ∘ γ) u).2 := by
      filter_upwards [(hγ.continuous.continuousAt (x := t)).eventually_mem
        (B.isOpenEmbedding.isOpen_range.mem_nhds hmem)] with u ⟨z, hz⟩
      show (β.levelBand d).level (α.loop i u).proj.1 = (B.coord (γ u)).2
      rw [← hz, B.coord_toFun, show (α.loop i u).proj.1 = (β.levelBand d).toFun z.swap from
        Subtype.ext (((he i u).trans hz.symm).trans rfl), LevelBand.level_toFun]
      rfl
    have hB : DifferentiableAt ℝ (B.coord ∘ γ) t :=
      ((((B.contMDiffAt_coord hmem).of_le (by simp)).comp t (hγ t)).contDiffAt).differentiableAt
        (by simp)
    intro h0
    apply hne
    rw [show (deriv (B.coord ∘ γ) t).2 = deriv (fun u => ((B.coord ∘ γ) u).2) t from
      (hasFDerivAt_snd.comp_hasDerivAt t hB.hasDerivAt).deriv.symm, ← hev.deriv_eq]
    exact (hasFDerivAt_fst.comp_hasDerivAt t hc.hasDerivAt).deriv.trans h0
  · rintro (i | i) t - -
    · exact hd.1 i t
    · exact (Fin.cast hn i).elim0
  · rintro (i | i) (i' | i') t - t' - hx hx' hz
    rotate_left
    all_goals try exact (Fin.cast hn i).elim0
    all_goals try exact (Fin.cast hn i').elim0
    obtain ⟨rfl, k, hk⟩ := hh i i' t t' (.inr (mem_iUnion.2 ⟨_, hcross hx⟩))
      (.inr (mem_iUnion.2 ⟨_, hcross hx'⟩)) hz
    exact ⟨rfl, k, hk, fun h => by simp at h⟩

variable {G : SurfaceGluing S} {Tp : ∀ k, IdealTriangulation (G.piece k)}
  {π : ∀ k, Fin (Tp k).numEdges → Fin T.numEdges} (htri : ∀ k, (G.piece k).IsIdealTriangle)
  (hG : G.IsCompatible T Tp π)
include htri hG

omit htri in
/-- A path in a piece over one face that comes to a point of an edge of the piece runs at last in
the sector of the face along the side under that edge. -/
theorem eventually_mem_sector_of_lift {k : Fin G.numPieces} {f : Fin T.numFaces}
    {ψ : EuclideanSpace ℝ (Fin 2) → (G.piece k).punctured} {E : Fin 3 → Fin (Tp k).numEdges}
    (hψc : ContinuousOn ψ truncatedTriangle)
    (hψ : ∀ z ∈ truncatedTriangle, (G.proj k (ψ z) : S.carrier) = T.face f z) (hE : Injective E)
    (hside : ∀ m, ∀ z ∈ stdTriangleSide m,
      (ψ z : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner)
    {P : Type*} {l : Filter P} [l.NeBot] {g : P → (G.piece k).punctured}
    {z₀ : (G.piece k).punctured} (hg : Tendsto g l (𝓝 z₀))
    (hface : ∀ᶠ u in l, (G.proj k (g u) : S.carrier) ∈ T.openFace f) {m : Fin 3}
    (hz₀ : (z₀ : (G.piece k).carrier) ∈ ((Tp k).edge (E m)).inner) :
    ∀ᶠ u in l, (G.proj k (g u) : S.carrier) ∈ T.face f '' stdTriangleSector m := by
  classical
  have hpt : ∀ z ∈ stdTriangleInterior, ∀ y : (G.piece k).punctured,
      (G.proj k y : S.carrier) = T.face f z → ψ z = y := fun z hz y hy => by
    have hzt := stdTriangleInterior_subset_truncatedTriangle hz
    refine SurfaceGluing.eq_of_proj_eq_same (Subtype.ext ((hψ z hzt).trans hy.symm)) ?_
    refine SurfaceGluing.mem_offCut_of_notMem_skeleton hG ?_
    rw [hψ z hzt]
    exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨z, hz, rfl⟩
  set δ : P → EuclideanSpace ℝ (Fin 2) := fun u =>
    if h : (G.proj k (g u) : S.carrier) ∈ T.openFace f then h.choose else 0
  have hδ : ∀ᶠ u in l, δ u ∈ stdTriangleInterior ∧ ψ (δ u) = g u ∧
      T.face f (δ u) = G.proj k (g u) := hface.mono fun u hu => by
    simp only [δ, dif_pos hu]
    exact ⟨hu.choose_spec.1, hpt _ hu.choose_spec.1 _ hu.choose_spec.2.symm, hu.choose_spec.2⟩
  have hK : ∀ᶠ u in l, δ u ∈ stdTriangle :=
    hδ.mono fun u hu => stdTriangleInterior_subset hu.1
  have hy : (G.proj k z₀ : S.carrier) ∈ T.skeleton :=
    .inr (mem_iUnion.2 ⟨_, SurfaceGluing.proj_mem_inner hG hz₀⟩)
  have hpc : Continuous fun y : (G.piece k).punctured => (G.proj k y : S.carrier) :=
    continuous_subtype_val.comp (G.proj_contMDiff k).continuous
  -- the only limit is the point of the side over the end
  have key : ∀ w ∈ stdTriangle, MapClusterPt w l δ →
      w ∈ stdTriangleSide m ∧ ψ w = z₀ := by
    intro w hw hc
    have hne := hc.neBot
    have hl : Filter.map δ l ≤ 𝓟 stdTriangleInterior :=
      le_principal_iff.2 (hδ.mono fun u hu => hu.1)
    have hl' : Filter.map δ l ≤ 𝓟 stdTriangle :=
      hl.trans (principal_mono.2 stdTriangleInterior_subset)
    have hfw : T.face f w = G.proj k z₀ := tendsto_nhds_unique
      ((T.face_continuousOn f w hw).mono_left (inf_le_inf_left _ hl'))
      (Tendsto.mono_left (tendsto_map'_iff.2 (((hpc.tendsto z₀).comp hg).congr'
        (hδ.mono fun u hu => hu.2.2.symm))) inf_le_right)
    have hwt : w ∈ truncatedTriangle :=
      ⟨hw, fun hv => (G.proj k z₀).2 (hfw ▸ (T.face_mem_marked_iff hw).2 hv)⟩
    have hψw : ψ w = z₀ := tendsto_nhds_unique
      ((hψc w hwt).mono_left (inf_le_inf_left _
        (hl.trans (principal_mono.2 stdTriangleInterior_subset_truncatedTriangle))))
      (Tendsto.mono_left (tendsto_map'_iff.2 (hg.congr' (hδ.mono fun u hu => hu.2.1.symm)))
        inf_le_right)
    rcases mem_stdTriangle_cases hw with hi | ⟨n, hn⟩ | ⟨n, hn⟩
    · exact absurd hy ((T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨w, hi, hfw⟩)
    · obtain rfl : n = m := hE (by
        by_contra hne'
        exact ((Tp k).edge_disjoint hne').notMem_of_mem_left (hψw ▸ hside n w hn) hz₀)
      exact ⟨hn, hψw⟩
    · exact absurd ⟨n, hn.symm⟩ hwt.2
  obtain ⟨w₀, hw₀, hc₀⟩ := isCompact_stdTriangle (f := Filter.map δ l) (le_principal_iff.2 hK)
  obtain ⟨hs₀, hψ₀⟩ := key w₀ hw₀ hc₀
  have hlim : Tendsto δ l (𝓝 w₀) :=
    isCompact_stdTriangle.tendsto_nhds_of_unique_mapClusterPt hK fun w hw hc => by
      obtain ⟨hs, hψw⟩ := key w hw hc
      exact SurfaceGluing.injOn_lift_face hψ hE hside
        (stdTriangleSide_subset_truncatedTriangle m hs)
        (stdTriangleSide_subset_truncatedTriangle m hs₀) (hψw.trans hψ₀.symm)
  filter_upwards [hlim.eventually (eventually_mem_stdTriangleSector hs₀), hδ] with u h1 h2
  exact ⟨δ u, h1 h2.1, h2.2.2⟩

/-- A vertical tangle over a normal link with different heights at the crossings has inverse images
of vertical arcs between different edges, so is in normal position, with the crossing numbers of
the link. -/
theorem IsNormal.exists_normalPreimage (h : T.IsNormal L) (hn : α.numArcs = 0)
    (hd : α.IsEmbeddedDiagram) (e : Fin α.numLoops ≃ Fin L.numComponents)
    (he : ∀ i t, ((α.loop i t).proj.1 : S.carrier) = surfaceCurve L (e i) t)
    (hh : ∀ i j s t, ((α.loop i s).proj.1 : S.carrier) ∈ T.skeleton →
      ((α.loop j t).proj.1 : S.carrier) ∈ T.skeleton →
      (α.loop i s).height = (α.loop j t).height → i = j ∧ ∃ k : ℤ, t = s + k) :
    ∃ β, G.IsNormal Tp α β ∧ (∀ k, (β k).IsEmbeddedDiagram) ∧
      T.crossingCount α = T.edgeCount L := by
  classical
  obtain ⟨bd⟩ := T.exists_edgeBands
  have hpos : ∀ l t, (strandPos α (.inl l) t : S.carrier) = surfaceCurve L (e l) t := he
  have hcuts : ∀ x : S.punctured, (∀ d, x ∉ (bd.levelBand d).strip 0 0) → x ∈ G.offCut :=
    fun x hx c hc => by
      obtain ⟨i, hi⟩ := hG.2.2 c
      exact hx ⟨i, show (T.edge i).inner ⊆ S.interior from hi ▸ G.cutArc_isInterior c⟩
        ((bd.strip_levelBand _).symm ▸ show (x : S.carrier) ∈ (T.edge i).inner from hi ▸ hc)
  have hcut : ∀ l t, surfaceCurve L (e l) t ∈ T.skeleton → strandPos α (.inl l) t ∉ G.offCut := by
    intro l t hs hoff
    rcases hs with hm | hE'
    · exact surfaceCurve_notMem_marked _ _ hm
    obtain ⟨i, hi⟩ := mem_iUnion.1 hE'
    obtain ⟨c, hc⟩ := SurfaceGluing.exists_cut htri hG (h.isInterior hi)
    exact hoff c (hc ▸ hpos l t ▸ hi)
  obtain ⟨β, hβ, hβl, hβa⟩ := exists_segmentPreimage_of_isAdmissible
    bd.pairwise_disjoint_levelBand hcuts
    (fun k x y hs hp hc => hG.eq_of_sameBoundaryEdge hs hp hc)
    (h.toIsTransverseToEdges.isAdmissible bd hn hd e he hh)
  have hK := isBreaks_cutBreaks bd.pairwise_disjoint_levelBand hcuts
    (h.toIsTransverseToEdges.isAdmissible bd hn hd e he hh)
  have hl0 : ∀ k, (β k).numLoops = 0 := hβl fun l => by
    obtain ⟨t, d, htd⟩ := h.meets_edge (e l)
    exact ⟨t, .inl ⟨trivial, hcut l t (.inr (mem_iUnion.2 ⟨d, htd⟩))⟩⟩
  have hproj : ∀ k {q : FramedPoint (G.piece k).punctured}, q ∈ (β k).support →
      G.framedProj k q ∈ α.support := fun k q hq => (hβ k).subset hq
  have hup : ∀ w ∈ α.support, ∃ c > (0 : ℝ), w.vector = (0, c) := by
    rintro w (hw | hw)
    · obtain ⟨l, t, rfl⟩ := mem_iUnion.1 hw
      exact hd.1 l t
    · obtain ⟨i, -⟩ := mem_iUnion.1 hw
      exact (Fin.cast hn i).elim0
  refine ⟨β, ⟨hβ, hd, hl0, fun k i heq => ?_⟩, fun k => ?_, funext fun d => ?_⟩
  · -- an arc with both ends on one edge gives a back arc
    obtain ⟨j, hj⟩ := hβa k i
    rcases hc : j.strand with l | l
    swap
    · exact (Fin.cast hn l).elim0
    set a := fun u => ((β k).arc i u).proj.1
    have hat : ∀ u ∈ Icc (0 : ℝ) 1,
        (G.proj k (a u) : S.carrier) = surfaceCurve L (e l) (j.time u) := fun u hu => by
      rw [← hpos, ← hc]
      exact congrArg (fun p : FramedPoint S.punctured => (p.proj.1 : S.carrier)) (hj u hu)
    obtain ⟨-, hlt, -, hle⟩ := j.stop_spec hK
    have hoff : ∀ t ∈ Ioo j.start j.stop, surfaceCurve L (e l) t ∉ T.skeleton := fun t ht hs =>
      not_le.2 ht.2 (hle t (hc.symm ▸ .inl ⟨trivial, hcut l t hs⟩) ht.1)
    obtain ⟨f, hf⟩ := T.exists_subset_openFace
      (isPreconnected_Ioo.image (surfaceCurve L (e l))
        (contMDiff_surfaceCurve (e l)).continuous.continuousOn)
      ((nonempty_Ioo.2 hlt).image _) (disjoint_left.2 fun _ ⟨t, ht, he'⟩ => he' ▸ hoff t ht)
    have htime : ∀ u ∈ Ioo (0 : ℝ) 1, j.time u ∈ Ioo j.start j.stop := fun u hu => by
      constructor <;> simp only [Segment.time] <;> nlinarith [hu.1, hu.2]
    have hface : ∀ u ∈ Ioo (0 : ℝ) 1, (G.proj k (a u) : S.carrier) ∈ T.openFace f := fun u hu => by
      rw [hat u (Ioo_subset_Icc_self hu)]
      exact hf (mem_image_of_mem _ (htime u hu))
    obtain ⟨k', ψ, E, hψc, hψ, hE, hside⟩ := SurfaceGluing.exists_piece_over_face htri hG f
    obtain rfl : k' = k := by
      obtain ⟨w, hw, hwa⟩ := hface (1 / 2) ⟨by norm_num, by norm_num⟩
      have hwt := stdTriangleInterior_subset_truncatedTriangle hw
      refine congrArg Sigma.fst (G.eq_of_proj_eq (x := ⟨k', ψ w⟩) (y := ⟨k, a (1 / 2)⟩)
        (Subtype.ext ((hψ w hwt).trans hwa)) (SurfaceGluing.mem_offCut_of_notMem_skeleton hG ?_))
      show (G.proj k' (ψ w) : S.carrier) ∉ T.skeleton
      rw [hψ w hwt]
      exact (T.disjoint_openFace_skeleton f).notMem_of_mem_left ⟨w, hw, rfl⟩
    obtain ⟨m, hm⟩ := hE.2 ((Tp k').endEdge (β k') (i, false))
    have hend : ∀ b, (a (endTime b) : (G.piece k').carrier) ∈ ((Tp k').edge (E m)).inner := by
      intro b
      rw [hm]
      cases b
      · exact (Tp k').endOnEdge_endEdge (β k') (i, false)
      · rw [heq]; exact (Tp k').endOnEdge_endEdge (β k') (i, true)
    have hac : ContinuousOn a (Icc 0 1) :=
      ((contMDiff_fst.comp (Bundle.contMDiff_proj (IB := thickeningModel) (n := ∞)
        (TangentSpace thickeningModel : (G.piece k').punctured × ℝ → Type _))).comp_contMDiffOn
          ((β k').isTangleBand.smooth i)).continuousOn
    have hsec : ∀ b, ∀ᶠ u in 𝓝[Ioo 0 1] (endTime b),
        surfaceCurve L (e l) (j.time u) ∈ T.face f '' stdTriangleSector m := fun b => by
      have : (𝓝[Ioo (0 : ℝ) 1] (endTime b)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
        rw [closure_Ioo zero_ne_one]; exact endTime_mem b)
      filter_upwards [eventually_mem_sector_of_lift hG hψc hψ hE.1 (fun m => (hside m).2)
        ((hac _ (endTime_mem b)).mono Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hface) (hend b), self_mem_nhdsWithin] with u hu hu'
      rwa [← hat u (Ioo_subset_Icc_self hu')]
    -- the times of the segment
    set τ : ℝ → ℝ := fun s => (s - j.start) / (j.stop - j.start)
    have hτ : ∀ s, j.time (τ s) = s := fun s => by
      simp only [Segment.time, τ]
      field_simp [(sub_pos.2 hlt).ne']
      ring
    have hτI : MapsTo τ (Ioo j.start j.stop) (Ioo 0 1) := fun s hs =>
      ⟨div_pos (sub_pos.2 hs.1) (sub_pos.2 hlt),
        (div_lt_one (sub_pos.2 hlt)).2 (by linarith [hs.2])⟩
    have hτc : Continuous τ := by fun_prop
    have hgerm : ∀ b, ∀ᶠ s in 𝓝[Ioo j.start j.stop] (j.time (endTime b)),
        surfaceCurve L (e l) s ∈ T.face f '' stdTriangleSector m := fun b => by
      have hb : τ (j.time (endTime b)) = endTime b := by
        simp only [Segment.time, τ]
        rw [add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hlt).ne']
      have h1 : Tendsto τ (𝓝[Ioo j.start j.stop] (j.time (endTime b)))
          (𝓝[Ioo 0 1] (endTime b)) := tendsto_nhdsWithin_iff.2
        ⟨by simpa only [hb] using (hτc.continuousWithinAt (s := Ioo j.start j.stop)
          (x := j.time (endTime b))).tendsto, eventually_nhdsWithin_of_forall hτI⟩
      exact (h1.eventually (hsec b)).mono fun s hs => by rwa [hτ] at hs
    refine h.not_isBackArc (e l) j.start j.stop (f, m)
      ⟨hlt, ?_, ?_, fun s hs => hf (mem_image_of_mem _ hs), ?_, ?_⟩
    · rw [← j.time_zero, ← hat 0 (left_mem_Icc.2 zero_le_one), ← (hside m).1]
      exact SurfaceGluing.proj_mem_inner hG (hend false)
    · rw [← j.time_one, ← hat 1 (right_mem_Icc.2 zero_le_one), ← (hside m).1]
      exact SurfaceGluing.proj_mem_inner hG (hend true)
    · have := hgerm false
      rwa [show endTime false = 0 from rfl, j.time_zero, nhdsWithin_Ioo_eq_nhdsGT hlt] at this
    · have := hgerm true
      rwa [show endTime true = 1 from rfl, j.time_one, nhdsWithin_Ioo_eq_nhdsLT hlt] at this
  · -- the pieces are embedded diagrams
    refine ⟨fun i => (Fin.cast (hl0 k) i).elim0, fun i t ht => ?_,
      fun i => (Fin.cast (hl0 k) i).elim0, fun i => (Fin.cast (hl0 k) i).elim0,
      fun i i' s hs t ht he' => ?_⟩
    · obtain ⟨c, hc, hv⟩ := hup _ (hproj k (strands_mem_support (c := .inr i) ht))
      refine ⟨c, hc, ?_⟩
      have hq : (β k).arc i t =
          ⟨((β k).arc i t).proj, ((0 : EuclideanSpace ℝ (Fin 2)), c)⟩ := by
        refine G.framedProj_injective_at rfl ?_
        rw [G.framedProj_vertical]
        exact Bundle.TotalSpace.ext rfl (heq_of_eq hv)
      rw [hq]
      rfl
    · refine (β k).isTangleBand.injective i i' s hs t ht (Prod.ext he' ?_)
      have h' := congrArg Prod.snd (hd.injOn_fst
        ⟨_, hproj k (strands_mem_support (c := .inr i) hs), rfl⟩
        ⟨_, hproj k (strands_mem_support (c := .inr i') ht), rfl⟩ (congrArg (G.proj k) he'))
      exact h'
  · rw [IdealTriangulation.crossingCount, edgeCount, crossingPoints]
    congr 2
    ext x
    simp only [mem_image, Tangle.image, Tangle.support, mem_iUnion, mem_union, mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨l, t, rfl⟩ | ⟨i, -⟩, rfl⟩, rfl⟩
      · exact ⟨e l, t, (hpos l t).symm⟩
      · exact (Fin.cast hn i).elim0
    · rintro ⟨l, t, rfl⟩
      refine ⟨_, ⟨_, .inl ⟨e.symm l, t, rfl⟩, rfl⟩, ?_⟩
      exact (hpos _ t).trans (by rw [e.apply_symm_apply])

end Canon.IdealTriangulation

end
