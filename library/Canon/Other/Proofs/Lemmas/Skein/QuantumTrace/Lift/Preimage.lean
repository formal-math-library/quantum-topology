import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Piece

/-!
# Tangles admissible at the cuts have inverse images

A tangle that crosses the zero lines of bands over the cuts transversally, upright and at different
heights has an inverse image in the pieces: its segments between the cuts lift to arcs, its loops
off the cuts to loops.

## Main results

* `Canon.Skein.exists_isPreimage_of_isAdmissible`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : Tangle S.punctured} {ι : Type*}
  {b : ι → LevelBand S.punctured}

/-- A point of a strand is a point of the tangle. -/
lemma strands_mem_support {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times c) :
    T.strands c t ∈ T.support := by
  rcases c with i | i
  · exact .inl (mem_iUnion.2 ⟨i, mem_range_self t⟩)
  · exact .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)

/-- A point of the tangle is a point of a strand. -/
lemma exists_of_mem_support {w : FramedPoint S.punctured} (h : w ∈ T.support) :
    ∃ c, ∃ t ∈ times c, T.strands c t = w := by
  rcases h with h | h
  · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
    exact ⟨.inl i, t, trivial, rfl⟩
  · obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 h
    exact ⟨.inr i, t, ht, rfl⟩

/-- A loop off the cuts lifts to a loop of one piece. -/
theorem exists_loop_lift {i : Fin T.numLoops} (hi : cutBreaks G T (.inl i) = ∅) :
    ∃ k, ∃ a : ℝ → FramedPoint (G.piece k).punctured,
      ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ a ∧ Periodic a 1 ∧
      (∀ t, G.framedProj k (a t) = T.loop i t) ∧ (∀ t, (𝓡∂ 2).IsInteriorPoint (a t).proj.1) ∧
      ∀ t, LinearIndependent ℝ
        ![curveVelocity thickeningModel (fun u => (a u).proj) t, (a t).2] := by
  classical
  have hoff : ∀ t, strandPos T (.inl i) t ∈ G.offCut := fun t => by
    by_contra h
    exact (hi.subset (.inl ⟨trivial, h⟩) : t ∈ (∅ : Set ℝ))
  have hsm := contMDiffOn_strandPos (T := T) (.inl i)
  obtain ⟨k, g, hg, hgp⟩ := G.exists_lift (X := ℝ) (f := strandPos T (.inl i))
    (continuousOn_univ.1 hsm.continuousOn) hoff
  have hlift : ∀ t, ∃ q : FramedPoint (G.piece k).punctured,
      q.proj = (g t, (T.loop i t).proj.2) ∧ G.framedProj k q = T.loop i t := fun t =>
    SurfaceGluing.exists_framedProj_eq_over (T.loop i t) k (g t) (hgp t)
  choose a hap haf using hlift
  have hgs : ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ g univ :=
    G.contMDiffOn_lift uniqueDiffOn_univ hsm hg.continuousOn fun t _ => hgp t
  have has : ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ a := contMDiffOn_univ.1 <|
    contMDiffOn_tangent_of_tangentMap (f := G.thickProj k)
      ((G.proj_contMDiff k).prodMap contMDiff_id) (fun x => by
        rw [G.mfderiv_thickProj k x, mfderiv_id]
        exact (G.proj_orientation k x.1).bijective.prodMap bijective_id)
      ((hgs.prodMk (contMDiff_snd.comp_contMDiffOn (contMDiffOn_strand_proj (.inl i)))).congr
        fun t _ => hap t)
      ((contMDiffOn_strands (.inl i)).congr fun t _ => haf t)
  have hper := T.isTangleBand.loops.periodic i
  refine ⟨k, a, has, fun t => ?_, haf, fun t => ?_, fun t => ?_⟩
  · refine G.framedProj_injective_at ?_ (by rw [haf, haf, hper t])
    rw [hap, hap, hper t]
    refine Prod.ext ?_ rfl
    refine SurfaceGluing.eq_of_proj_eq_same ?_ (hgp (t + 1) ▸ hoff (t + 1))
    rw [hgp, hgp]
    exact congrArg (fun p => p.proj.1) (hper t)
  · rw [hap]
    by_contra hn
    have h := SurfaceGluing.isBoundaryPoint_proj
      (not_not.1 fun h => hn (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h))
      (hgp t ▸ hoff t)
    rw [hgp] at h
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (T.isTangleBand.loop_interior i t) h
  · have hd : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (a u).proj) t :=
      (contMDiffAt_proj_comp (has t)).mdifferentiableAt (by simp)
    have hT := T.isTangleBand.loops.independent i t
    have hv : mfderiv thickeningModel thickeningModel (G.thickProj k) (a t).proj (a t).2 =
        (T.loop i t).2 := congrArg FramedPoint.vector (haf t)
    have hw : mfderiv thickeningModel thickeningModel (G.thickProj k) (a t).proj
        (curveVelocity thickeningModel (fun u => (a u).proj) t) =
          curveVelocity thickeningModel (fun u => (T.loop i u).proj) t := by
      rw [curveVelocity, curveVelocity, show (fun u => (T.loop i u).proj) =
        G.thickProj k ∘ fun u => (a u).proj from funext fun u =>
          (congrArg (fun p : FramedPoint S.punctured => p.proj) (haf u)).symm,
        mfderiv_comp t (((G.proj_contMDiff k).prodMap contMDiff_id).mdifferentiableAt (n := ∞)
          (by simp) : MDifferentiableAt thickeningModel thickeningModel (G.thickProj k) (a t).proj)
          hd]
      rfl
    refine LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1 hT x y ?_
    have := congrArg (mfderiv thickeningModel thickeningModel (G.thickProj k) (a t).proj) hxy
    erw [map_add, map_smul, map_smul, map_zero, hw, hv] at this
    exact this

/-- Ends at one height over one boundary edge of a piece lie at one point. -/
lemma eq_of_sameBoundaryEdge_height (hb : Pairwise (Disjoint on fun e => (b e).range))
    (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
    (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
      G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)
    (hT : IsAdmissible b (fun _ => 0) T.strands) {k : Fin G.numPieces}
    {q q' : FramedPoint (G.piece k).punctured} {c c' : Fin T.numLoops ⊕ Fin T.numArcs} {t t' : ℝ}
    (ht : t ∈ times c) (ht' : t' ∈ times c') (hq : G.framedProj k q = T.strands c t)
    (hq' : G.framedProj k q' = T.strands c' t') (hs : SameBoundaryEdge q.proj.1 q'.proj.1)
    (hh : q.proj.2 = q'.proj.2) : q.proj = q'.proj := by
  refine Prod.ext ?_ hh
  have hp : G.proj k q.proj.1 = strandPos T c t :=
    congrArg (fun p : FramedPoint S.punctured => p.proj.1) hq
  have hp' : G.proj k q'.proj.1 = strandPos T c' t' :=
    congrArg (fun p : FramedPoint S.punctured => p.proj.1) hq'
  have hz : (T.strands c t).proj.2 = (T.strands c' t').proj.2 := by
    rw [← congrArg (fun p : FramedPoint S.punctured => p.proj.2) hq,
      ← congrArg (fun p : FramedPoint S.punctured => p.proj.2) hq']
    exact hh
  have hB : q.proj.1 ∈ (𝓡∂ 2).boundary (G.piece k).punctured :=
    connectedComponentIn_nonempty_iff.1 ⟨_, hs⟩
  by_cases hx : G.proj k q.proj.1 ∈ G.offCut
  · have hsS := SurfaceGluing.sameBoundaryEdge_proj hs hx
    have hbS : (𝓡∂ 2).IsBoundaryPoint (G.proj k q.proj.1) :=
      SurfaceGluing.isBoundaryPoint_proj hB hx
    have hbS' : (𝓡∂ 2).IsBoundaryPoint (G.proj k q'.proj.1) :=
      connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _ hsS
    rw [hp] at hbS hsS
    rw [hp'] at hbS' hsS
    refine SurfaceGluing.eq_of_proj_eq_same ?_ hx
    rw [hp, hp']
    rcases c with i | i
    · exact absurd hbS (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (T.isTangleBand.loop_interior i t))
    rcases c' with i' | i'
    · exact absurd hbS' (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (T.isTangleBand.loop_interior i' t'))
    obtain ⟨e, rfl⟩ := T.mem_endTimes_of_boundary i ht hbS
    obtain ⟨e', rfl⟩ := T.mem_endTimes_of_boundary i' ht' hbS'
    by_cases he : (i, e) = (i', e')
    · cases he
      rfl
    · exact absurd hz (T.isTangleBand.heights_ne (i, e) (i', e') he hsS)
  · set C := connectedComponentIn ((𝓡∂ 2).boundary (G.piece k).punctured) q.proj.1 with hC
    have hCb : ∀ w ∈ C, ∃ e, G.proj k w ∈ (b e).strip 0 0 := fun w hw => by
      by_contra hn
      have hoff := hcuts _ (not_exists.1 hn)
      have hsw : SameBoundaryEdge w q.proj.1 := by
        show q.proj.1 ∈ connectedComponentIn ((𝓡∂ 2).boundary (G.piece k).punctured) w
        rw [← connectedComponentIn_eq hw]
        exact mem_connectedComponentIn hB
      have hbS : (𝓡∂ 2).IsBoundaryPoint (G.proj k q.proj.1) :=
        connectedComponentIn_subset ((𝓡∂ 2).boundary S.punctured) _
          (SurfaceGluing.sameBoundaryEdge_proj hsw hoff)
      exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (SurfaceGluing.isInteriorPoint_of_notMem_offCut hcuts hx) hbS
    obtain ⟨e, he⟩ := hCb _ (mem_connectedComponentIn hB)
    obtain ⟨e', he'⟩ := hCb _ hs
    have hsub : C ⊆ G.proj k ⁻¹' (b e).range := by
      refine (isPreconnected_connectedComponentIn).subset_left_of_subset_union
        ((b e).isOpen_range.preimage (G.proj_contMDiff k).continuous)
        (v := ⋃ l : {l // l ≠ e}, G.proj k ⁻¹' (b l).range)
        (isOpen_iUnion fun l => (b l).isOpen_range.preimage (G.proj_contMDiff k).continuous)
        (disjoint_iUnion_right.2 fun l => (hb l.2).symm.preimage _) (fun w hw => ?_)
        ⟨_, mem_connectedComponentIn hB, (b e).strip_subset_range 0 0 he⟩
      obtain ⟨l, hl⟩ := hCb w hw
      rcases eq_or_ne l e with rfl | hne
      exacts [.inl ((b l).strip_subset_range 0 0 hl),
        .inr (mem_iUnion.2 ⟨⟨l, hne⟩, (b l).strip_subset_range 0 0 hl⟩)]
    obtain rfl : e' = e := by
      by_contra hne
      exact (hb hne).notMem_of_mem_left ((b e').strip_subset_range 0 0 he') (hsub hs)
    rw [hp] at he
    rw [hp'] at he'
    have hst := (hT e').heights c c' t ht t' ht' he he' hz
    refine hedge k _ _ hs ?_ hx
    rw [hp, hp']
    exact (congrArg (fun p : FramedPoint S.punctured => p.proj.1)
      (T.isTangle_strands.eq_of_sameTime hst)).symm

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hedge : ∀ (k : Fin G.numPieces) (x y : (G.piece k).punctured), SameBoundaryEdge x y →
    G.proj k x = G.proj k y → G.proj k x ∉ G.offCut → x = y)
  (hT : IsAdmissible b (fun _ => 0) T.strands)
include hb hcuts hedge hT

/-- Numbered lifts to one piece of distinct segments and of distinct loops off the cuts are the
strands of a tangle. -/
theorem isTangleBand_of_lifts {k : Fin G.numPieces} {na nl : ℕ}
    {seg : Fin na → Segment (cutBreaks G T)} (hseg : Injective seg)
    {A : Fin na → ℝ → FramedPoint (G.piece k).punctured}
    (hAs : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (A j) (Icc 0 1))
    (hA : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      G.framedProj k (A j u) = T.strands (seg j).strand ((seg j).time u))
    {loop : Fin nl → Fin T.numLoops} (hloop : Injective loop)
    (hnone : ∀ i, cutBreaks G T (.inl (loop i)) = ∅)
    {l : Fin nl → ℝ → FramedPoint (G.piece k).punctured}
    (hls : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (l i)) (hlp : ∀ i, Periodic (l i) 1)
    (hlf : ∀ i t, G.framedProj k (l i t) = T.loop (loop i) t)
    (hli : ∀ i t, (𝓡∂ 2).IsInteriorPoint (l i t).proj.1)
    (hlv : ∀ i t, LinearIndependent ℝ
      ![curveVelocity thickeningModel (fun u => (l i u).proj) t, (l i t).2]) :
    IsTangleBand l A := by
  have hK := isBreaks_cutBreaks hb hcuts hT
  have hthick : ∀ {q q' : FramedPoint (G.piece k).punctured}, q.proj = q'.proj →
      (G.framedProj k q).proj = (G.framedProj k q').proj := fun h => congrArg (G.thickProj k) h
  have htime : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1, (seg j).time u ∈ times (seg j).strand := fun j u hu =>
    (seg j).Icc_subset_times hK ((seg j).time_mem_Icc hK hu)
  have hint := fun j u (hu : u ∈ Icc (0 : ℝ) 1) =>
    lift_interior_boundary hcuts hK (seg j) hu (hA j u hu)
  have hendu : ∀ e, endTime e = 0 ∨ endTime e = 1 := fun e => by cases e <;> simp [endTime]
  -- arcs meet only in themselves
  have hinj : ∀ j j', ∀ u ∈ Icc (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1,
      (A j u).proj = (A j' u').proj → j = j' ∧ u = u' := by
    intro j j' u hu u' hu' he
    have hst : SameTime (seg j).strand ((seg j).time u) (seg j').strand ((seg j').time u') :=
      T.isTangle_strands.sameTime_of_proj_eq (htime j u hu) (htime j' u' hu')
        (by rw [← hA j u hu, ← hA j' u' hu']; exact hthick he)
    rcases Segment.eq_of_sameTime hK hu hu' hst with ⟨h1, h2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hseg h1, h2⟩
    · exact absurd (congrArg Prod.fst he)
        (lift_ne_of_meet hK (hAs j) (hA j) hb hcuts hT (hAs j') (hA j') hst)
    · exact absurd (congrArg Prod.fst he).symm
        (lift_ne_of_meet hK (hAs j') (hA j') hb hcuts hT (hAs j) (hA j) hst.symm)
  exact
    { loops :=
      { smooth := hls
        periodic := hlp
        injective := fun i i' s t he => by
          have he' : (T.loop (loop i) s).proj = (T.loop (loop i') t).proj := by
            rw [← hlf i s, ← hlf i' t]
            exact hthick he
          obtain ⟨h1, h2⟩ := T.isTangleBand.loops.injective _ _ s t he'
          exact ⟨hloop h1, h2⟩
        independent := hlv }
      smooth := hAs
      injective := fun i i' s hs t ht he => hinj _ _ s hs t ht he
      disjoint := fun i i' s t ht he => by
        have hst := T.isTangle_strands.sameTime_of_proj_eq (c := .inl (loop i)) (s := s)
          trivial (htime i' t ht) (by
            rw [← hA i' t ht, show T.strands (.inl (loop i)) s = _ from (hlf i s).symm]
            exact hthick he)
        have hm := (seg i').start_mem
        rw [← hst.1, hnone] at hm
        exact hm
      loop_height := fun i t => by
        show (l i t).proj.2 ∈ _
        rw [show (l i t).proj.2 = (T.loop (loop i) t).proj.2 from
          congrArg (fun p : FramedPoint S.punctured => p.proj.2) (hlf i t)]
        exact T.isTangleBand.loop_height _ t
      arc_height := fun i t ht => by
        show (A i t).proj.2 ∈ _
        rw [show (A i t).proj.2 = _ from
          congrArg (fun p : FramedPoint S.punctured => p.proj.2) (hA i t ht)]
        exact T.isTangle_strands.height_mem (htime _ t ht)
      loop_interior := hli
      arc_interior := fun i t ht => (hint _ t (Ioo_subset_Icc_self ht)).1 ht
      end_boundary := fun i e => (hint _ _ (endTime_mem e)).2 (hendu e)
      transverse := fun i e => lift_transverse hK (hAs _) (hA _) hb hcuts hT (hendu e)
      independent := fun i t ht => lift_independent hK (hAs _) (hA _) ht
      vertical := fun i e => lift_vertical hK (hA _) hb hcuts hT (hendu e)
      heights_ne := fun p p' hne hs hh => hne <| by
        obtain ⟨i, e⟩ := p
        obtain ⟨i', e'⟩ := p'
        obtain ⟨h1, h2⟩ := hinj _ _ _ (endTime_mem e) _ (endTime_mem e')
          (eq_of_sameBoundaryEdge_height hb hcuts hedge hT (htime _ _ (endTime_mem e))
            (htime _ _ (endTime_mem e')) (hA _ _ (endTime_mem e)) (hA _ _ (endTime_mem e')) hs hh)
        obtain rfl : i = i' := h1
        refine Prod.ext rfl ?_
        cases e <;> cases e' <;>
          first | rfl | exact absurd h2 zero_ne_one | exact absurd h2 one_ne_zero }

/-- Lifts to one piece of distinct segments and of distinct loops off the cuts form a tangle. -/
theorem exists_tangle_of_lifts {k : Fin G.numPieces} {J L : Type*} [Finite J] [Finite L]
    {seg : J → Segment (cutBreaks G T)} (hseg : Injective seg)
    {A : J → ℝ → FramedPoint (G.piece k).punctured}
    (hAs : ∀ j, ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (A j) (Icc 0 1))
    (hA : ∀ j, ∀ u ∈ Icc (0 : ℝ) 1,
      G.framedProj k (A j u) = T.strands (seg j).strand ((seg j).time u))
    {loop : L → Fin T.numLoops} (hloop : Injective loop)
    (hnone : ∀ i, cutBreaks G T (.inl (loop i)) = ∅)
    {l : L → ℝ → FramedPoint (G.piece k).punctured}
    (hls : ∀ i, ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ (l i)) (hlp : ∀ i, Periodic (l i) 1)
    (hlf : ∀ i t, G.framedProj k (l i t) = T.loop (loop i) t)
    (hli : ∀ i t, (𝓡∂ 2).IsInteriorPoint (l i t).proj.1)
    (hlv : ∀ i t, LinearIndependent ℝ
      ![curveVelocity thickeningModel (fun u => (l i u).proj) t, (l i t).2]) :
    ∃ B : Tangle (G.piece k).punctured,
      B.support = (⋃ i, range (l i)) ∪ (⋃ j, A j '' Icc 0 1) ∧
      (IsEmpty L → B.numLoops = 0) ∧ ∀ i, ∃ j, B.arc i = A j := by
  obtain ⟨na, ⟨ea⟩⟩ := Finite.exists_equiv_fin J
  obtain ⟨nl, ⟨el⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨⟨nl, na, fun i => l (el.symm i), fun i => A (ea.symm i),
    isTangleBand_of_lifts hb hcuts hedge hT (hseg.comp ea.symm.injective)
      (fun i => hAs (ea.symm i)) (fun i => hA (ea.symm i)) (hloop.comp el.symm.injective)
      (fun i => hnone (el.symm i)) (fun i => hls (el.symm i)) (fun i => hlp (el.symm i))
      (fun i => hlf (el.symm i)) (fun i => hli (el.symm i)) fun i => hlv (el.symm i)⟩,
    ?_, fun hL => by simpa using Fintype.card_congr (el.symm.trans (Equiv.equivEmpty L)),
    fun i => ⟨ea.symm i, rfl⟩⟩
  show (⋃ i, range (l (el.symm i))) ∪ (⋃ i, A (ea.symm i) '' Icc 0 1) = _
  rw [el.symm.surjective.iUnion_comp fun i => range (l i),
    ea.symm.surjective.iUnion_comp fun j => A j '' Icc 0 1]

open scoped Classical in
/-- A tangle admissible at the zero lines of bands over the cuts has an inverse image whose arcs
lift segments of the tangle, and without loops if every loop of the tangle meets a cut. -/
theorem exists_segmentPreimage_of_isAdmissible :
    ∃ β, G.IsPreimage T β ∧
      ((∀ i, (cutBreaks G T (.inl i)).Nonempty) → ∀ k, (β k).numLoops = 0) ∧
      ∀ k i, ∃ j : Segment (cutBreaks G T), ∀ u ∈ Icc (0 : ℝ) 1,
        G.framedProj k ((β k).arc i u) = T.strands j.strand (j.time u) := by
  have hK := isBreaks_cutBreaks hb hcuts hT
  have : Finite (Segment (cutBreaks G T)) := hK.finite_segment
  choose κ a₀ has₀ ha₀ using fun j => exists_segment_lift hK j
  choose κ' l₀ hl₀ using fun i : {i : Fin T.numLoops // cutBreaks G T (.inl i) = ∅} =>
    exists_loop_lift i.2
  suffices h : ∀ k, ∃ B : Tangle (G.piece k).punctured,
      B.support = G.framedProj k ⁻¹' T.support ∧
      ((∀ i, (cutBreaks G T (.inl i)).Nonempty) → B.numLoops = 0) ∧
      ∀ i, ∃ j : Segment (cutBreaks G T), ∀ u ∈ Icc (0 : ℝ) 1,
        G.framedProj k (B.arc i u) = T.strands j.strand (j.time u) by
    choose β hβ hβl hβa using h
    exact ⟨β, hβ, fun hne k => hβl k hne, hβa⟩
  intro k
  have hA : ∀ j : {j // κ j = k}, ∃ a : ℝ → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ a (Icc 0 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G.framedProj k (a u) = T.strands j.1.strand (j.1.time u)) ∧
      ∀ u, (⟨k, (a u).proj.1⟩ : Σ l, (G.piece l).punctured) =
        ⟨κ j.1, (a₀ j.1 u).proj.1⟩ := by
    rintro ⟨j, rfl⟩
    exact ⟨a₀ j, has₀ j, ha₀ j, fun _ => rfl⟩
  choose A hAs hA hA₀ using hA
  have hL : ∀ i : {i // κ' i = k}, ∃ a : ℝ → FramedPoint (G.piece k).punctured,
      ContMDiff 𝓘(ℝ) thickeningModel.tangent ∞ a ∧ Periodic a 1 ∧
      (∀ t, G.framedProj k (a t) = T.loop i.1 t) ∧ (∀ t, (𝓡∂ 2).IsInteriorPoint (a t).proj.1) ∧
      (∀ t, LinearIndependent ℝ
        ![curveVelocity thickeningModel (fun u => (a u).proj) t, (a t).2]) ∧
      ∀ t, (⟨k, (a t).proj.1⟩ : Σ l, (G.piece l).punctured) =
        ⟨κ' i.1, (l₀ i.1 t).proj.1⟩ := by
    rintro ⟨i, rfl⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hl₀ i
    exact ⟨l₀ i, h1, h2, h3, h4, h5, fun _ => rfl⟩
  choose L hLs hLp hLf hLi hLv hL₀ using hL
  obtain ⟨B, hB, hBl, hBa⟩ := exists_tangle_of_lifts hb hcuts hedge hT
    (seg := fun j : {j // κ j = k} => j.1) Subtype.val_injective hAs hA
    (loop := fun i : {i // κ' i = k} => i.1.1) (fun i i' h => Subtype.ext (Subtype.ext h))
    (fun i => i.1.2) hLs hLp hLf hLi hLv
  refine ⟨B, hB.trans (Subset.antisymm ?_ fun z hz => ?_),
    fun hne => hBl ⟨fun i => (hne i.1.1).ne_empty i.1.2⟩, fun i => ?_⟩
  rotate_left 2
  · obtain ⟨j, hj⟩ := hBa i
    exact ⟨j.1, fun u hu => hj ▸ hA j u hu⟩
  · rintro _ (h | h)
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 h
      show G.framedProj k (L i t) ∈ T.support
      rw [hLf]
      exact .inl (mem_iUnion.2 ⟨_, mem_range_self t⟩)
    · obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 h
      show G.framedProj k (A j u) ∈ T.support
      rw [hA j u hu]
      exact strands_mem_support (j.1.Icc_subset_times hK (j.1.time_mem_Icc hK hu))
  obtain ⟨c, t, ht, hct⟩ := exists_of_mem_support (hz : G.framedProj k z ∈ T.support)
  have hzp : G.proj k z.proj.1 = strandPos T c t :=
    congrArg (fun p : FramedPoint S.punctured => p.proj.1) hct.symm
  have hsame : ∀ {q : FramedPoint (G.piece k).punctured}, G.framedProj k q = G.framedProj k z →
      (⟨k, q.proj.1⟩ : Σ l, (G.piece l).punctured) = ⟨k, z.proj.1⟩ → q = z := fun hq he =>
    G.framedProj_injective_at (Prod.ext (eq_of_heq (Sigma.mk.inj he).2)
      (congrArg (fun p : FramedPoint S.punctured => p.proj.2) hq :)) hq
  by_cases hne : (cutBreaks G T c).Nonempty
  · obtain ⟨j, u, hu, hst, hu1⟩ := hK.exists_segment hne ht
    -- a segment through the point whose lift is in the piece of the point
    suffices h : ∃ j, ∃ u ∈ Icc (0 : ℝ) 1, SameTime j.strand (j.time u) c t ∧
        (⟨κ j, (a₀ j u).proj.1⟩ : Σ l, (G.piece l).punctured) = ⟨k, z.proj.1⟩ by
      obtain ⟨j, u, hu, hst, he⟩ := h
      have hk : κ j = k := congrArg Sigma.fst he
      refine .inr (mem_iUnion.2 ⟨⟨j, hk⟩, u, hu, hsame ?_ ((hA₀ ⟨j, hk⟩ u).trans he)⟩)
      rw [hA ⟨j, hk⟩ u hu, ← hct]
      exact (T.isTangle_strands.eq_of_sameTime hst).symm
    have hover : ∀ j u, u ∈ Icc (0 : ℝ) 1 → SameTime j.strand (j.time u) c t →
        G.proj (κ j) (a₀ j u).proj.1 = strandPos T c t := fun j u hu hst =>
      (congrArg (fun p : FramedPoint S.punctured => p.proj.1) (ha₀ j u hu)).trans
        (congrArg (fun p : FramedPoint S.punctured => p.proj.1)
          (T.isTangle_strands.eq_of_sameTime hst)).symm
    by_cases hoff : strandPos T c t ∈ G.offCut
    · exact ⟨j, u, hu, hst, SurfaceGluing.eq_of_proj_eq
        (x := ⟨κ j, (a₀ j u).proj.1⟩) (y := ⟨k, z.proj.1⟩) ((hover j u hu hst).trans hzp.symm)
        (by show G.proj _ _ ∈ _; rw [hover j u hu hst]; exact hoff)⟩
    have hin := mem_innerTimes_of_cut hcuts ht hoff
    have htK : t ∈ cutBreaks G T c := .inl ⟨ht, hoff⟩
    obtain rfl := hu1 htK hin
    obtain ⟨j', hst'⟩ := hK.exists_segment_start htK fun hc => by
      rcases c with i | i
      · simp at hc
      · exact hin.2
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    set e₁ : Σ l, (G.piece l).punctured := ⟨κ j, (a₀ j 1).proj.1⟩
    set e₀ : Σ l, (G.piece l).punctured := ⟨κ j', (a₀ j' 0).proj.1⟩
    have hne' : e₁ ≠ e₀ := by
      intro he
      have hk : κ j' = κ j := (congrArg Sigma.fst he).symm
      obtain ⟨a', has', ha', ha''⟩ : ∃ a' : ℝ → FramedPoint (G.piece (κ j)).punctured,
          ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ a' (Icc 0 1) ∧
          (∀ u ∈ Icc (0 : ℝ) 1, G.framedProj (κ j) (a' u) = T.strands j'.strand (j'.time u)) ∧
          ∀ u, (⟨κ j, (a' u).proj.1⟩ : Σ l, (G.piece l).punctured) =
            ⟨κ j', (a₀ j' u).proj.1⟩ := by
        rw [← hk]
        exact ⟨a₀ j', has₀ j', ha₀ j', fun _ => rfl⟩
      exact lift_ne_of_meet hK (has₀ j) (ha₀ j) hb hcuts hT has' ha' (hst.trans hst'.symm)
        (eq_of_heq (Sigma.mk.inj (he.trans (ha'' 0).symm)).2)
    obtain ⟨e, hcc⟩ : ∃ e, (strandPos T c t : S.carrier) ∈ (G.cutArc e).inner := by
      simpa [SurfaceGluing.offCut] using hoff
    obtain ⟨p₁, p₀, -, hp⟩ := Set.ncard_eq_two.1 (G.fibre_cut _ ⟨e, hcc⟩).1
    have hm1 := hp.subset (show e₁ ∈ {p : Σ l, (G.piece l).punctured |
      G.proj p.1 p.2 = strandPos T c t} from hover j 1 hu hst)
    have hm0 := hp.subset (show e₀ ∈ {p : Σ l, (G.piece l).punctured |
      G.proj p.1 p.2 = strandPos T c t} from hover j' 0 h0 hst')
    have hmz := hp.subset (show (⟨k, z.proj.1⟩ : Σ l, (G.piece l).punctured) ∈
      {p : Σ l, (G.piece l).punctured | G.proj p.1 p.2 = strandPos T c t} from hzp)
    rcases hm1 with h1 | h1 <;> rcases hm0 with h2 | h2 <;> rcases hmz with h3 | h3 <;>
      first
      | exact absurd (h1.trans h2.symm) hne'
      | exact ⟨j, 1, hu, hst, h1.trans h3.symm⟩
      | exact ⟨j', 0, h0, hst', h2.trans h3.symm⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    rcases c with i | i
    · set p : {i : Fin T.numLoops // cutBreaks G T (.inl i) = ∅} := ⟨i, hne⟩
      have hoff : strandPos T (.inl i) t ∈ G.offCut := by
        by_contra h
        exact (hne.subset (.inl ⟨trivial, h⟩) : t ∈ (∅ : Set ℝ))
      have he : (⟨κ' p, (l₀ p t).proj.1⟩ : Σ l, (G.piece l).punctured) = ⟨k, z.proj.1⟩ := by
        have hp : G.proj (κ' p) (l₀ p t).proj.1 = strandPos T (.inl i) t :=
          congrArg (fun q : FramedPoint S.punctured => q.proj.1) ((hl₀ p).2.2.1 t)
        exact SurfaceGluing.eq_of_proj_eq (x := ⟨κ' p, (l₀ p t).proj.1⟩)
          (y := ⟨k, z.proj.1⟩) (hp.trans hzp.symm) (by show G.proj _ _ ∈ _; rw [hp]; exact hoff)
      have hk : κ' p = k := congrArg Sigma.fst he
      refine .inl (mem_iUnion.2 ⟨⟨p, hk⟩, t, hsame ?_ ((hL₀ ⟨p, hk⟩ t).trans he)⟩)
      rw [hLf, ← hct]
      rfl
    · exact absurd ((hK.mem_ends i).1) (hne ▸ notMem_empty (0 : ℝ))

/-- A tangle admissible at the zero lines of bands over the cuts has an inverse image. -/
theorem exists_isPreimage_of_isAdmissible : ∃ β, G.IsPreimage T β :=
  (exists_segmentPreimage_of_isAdmissible hb hcuts hedge hT).imp fun _ h => h.1

end Canon.Skein

end
