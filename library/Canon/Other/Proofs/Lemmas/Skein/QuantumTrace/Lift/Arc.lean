import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Breaks
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.FramedLift
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Side
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.LocalRelations.Column
import Canon.Other.Proofs.Lemmas.Skein.StatedCharacter.GluedSigns

/-!
# Segments of a tangle in the pieces

A tangle admissible at the zero lines of bands over the cuts meets the cuts finitely often. Between
two breaks it lifts to one piece, as an arc of a tangle of that piece.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} (G : SurfaceGluing S) (T : Tangle S.punctured)

/-- The position on the surface of a strand. -/
def strandPos (c : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ) : S.punctured := (T.strands c t).proj.1

/-- The velocity on the surface of a strand, within its times. -/
def strandVelocity (c : Fin T.numLoops ⊕ Fin T.numArcs) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (strandPos T c) (times c) t (1 : ℝ)

/-- The times at which a tangle is broken: those over the cuts and the ends of the arcs. -/
def cutBreaks (c : Fin T.numLoops ⊕ Fin T.numArcs) : Set ℝ :=
  {t ∈ times c | strandPos T c t ∉ G.offCut} ∪ Sum.elim (fun _ => ∅) (fun _ => {0, 1}) c

variable {G T}

/-- The times of a strand have unique derivatives. -/
lemma uniqueMDiffWithinAt_times {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times c) :
    UniqueMDiffWithinAt 𝓘(ℝ) (times c) t := by
  rcases c with i | i
  · exact uniqueMDiffWithinAt_univ 𝓘(ℝ)
  · exact (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt

/-- A strand is smooth on its times. -/
lemma contMDiffOn_strands (c : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ (T.strands c) (times c) := by
  rcases c with i | i
  · exact (T.isTangleBand.loops.smooth i).contMDiffOn
  · exact T.isTangleBand.smooth i

/-- The thickened position of a strand is smooth on its times. -/
lemma contMDiffOn_strand_proj (c : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) thickeningModel ∞ (fun t => (T.strands c t).proj) (times c) :=
  (Bundle.contMDiff_proj (IB := thickeningModel)
    (TangentSpace thickeningModel : S.punctured × ℝ → Type _)).comp_contMDiffOn
    (contMDiffOn_strands c)

/-- The position of a strand is smooth on its times. -/
lemma contMDiffOn_strandPos (c : Fin T.numLoops ⊕ Fin T.numArcs) :
    ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (strandPos T c) (times c) :=
  contMDiff_fst.comp_contMDiffOn (contMDiffOn_strand_proj c)

/-- Off the ends the velocity is the derivative. -/
lemma strandVelocity_eq {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ innerTimes c) :
    strandVelocity T c t = mfderiv 𝓘(ℝ) (𝓡∂ 2) (strandPos T c) t (1 : ℝ) := by
  have h : times c ∈ 𝓝 t :=
    mem_of_superset ((isOpen_innerTimes c).mem_nhds ht) (innerTimes_subset_times c)
  rw [strandVelocity, mfderivWithin_of_mem_nhds h]

/-- The velocity on the surface is the same at equal parameters. -/
lemma strandVelocity_eq_of_sameTime {c c' : Fin T.numLoops ⊕ Fin T.numArcs} {t t' : ℝ}
    (h : SameTime c t c' t') : strandVelocity T c' t' = strandVelocity T c t := by
  obtain ⟨rfl, k, rfl, hk⟩ := h
  rcases c with i | i
  · have hd : ∀ u, MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (strandPos T (.inl i)) u := fun u =>
      ((contMDiffOn_strandPos (.inl i)).contMDiffAt (univ_mem (f := 𝓝 u))).mdifferentiableAt
        (by simp)
    have hp : strandPos T (.inl i) ∘ (· + (k : ℝ)) = strandPos T (.inl i) := funext fun u => by
      have := (T.isTangleBand.loops.periodic i).int_mul k u
      simp only [mul_one] at this
      exact congrArg (fun q => q.proj.1) this
    have ht : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ) (· + (k : ℝ)) t :=
      (differentiableAt_id.add_const _).mdifferentiableAt
    rw [strandVelocity_eq (c := .inl i) (t := t + k) trivial,
      strandVelocity_eq (c := .inl i) (t := t) trivial]
    conv_rhs => rw [← hp]
    rw [mfderiv_comp t (hd _) ht, mfderiv_eq_fderiv]
    show _ = mfderiv 𝓘(ℝ) (𝓡∂ 2) (strandPos T (.inl i)) (t + k) (fderiv ℝ (· + (k : ℝ)) t 1)
    rw [fderiv_add_const, fderiv_fun_id]
    rfl
  · simp [hk rfl]

/-- A curve in the thickening has the position velocity as first component of its velocity. -/
lemma fst_mfderivWithin {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] {q : ℝ → F × ℝ} {s : Set ℝ} {t : ℝ}
    (hq : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel q s t)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ) s t) :
    (show EuclideanSpace ℝ (Fin 2) × ℝ from
        mfderivWithin 𝓘(ℝ) thickeningModel q s t (1 : ℝ)).1 =
      mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (fun u => (q u).1) s t (1 : ℝ) := by
  rw [show (fun u => (q u).1) = Prod.fst ∘ q from rfl,
    mfderiv_comp_mfderivWithin t mdifferentiableAt_fst hq hs, mfderiv_fst]
  rfl

variable {ι : Type*} {b : ι → LevelBand S.punctured}
  (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hT : IsAdmissible b (fun _ => 0) T.strands)
include hb hcuts hT

omit hb hT in
/-- A time over a cut is an inner time. -/
lemma mem_innerTimes_of_cut {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times c)
    (h : strandPos T c t ∉ G.offCut) : t ∈ innerTimes c :=
  T.isTangle_strands.mem_innerTimes ht (SurfaceGluing.isInteriorPoint_of_notMem_offCut hcuts h)

omit hb in
/-- Over a cut the strand moves across it. -/
lemma mfderiv_level_strandVelocity_ne_zero {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times c) (h : strandPos T c t ∉ G.offCut) (e : ι)
    (he : strandPos T c t ∈ (b e).strip 0 0) :
    mfderiv (𝓡∂ 2) 𝓘(ℝ) (b e).level (strandPos T c t) (strandVelocity T c t) ≠ (0 : ℝ) := by
  rw [strandVelocity_eq (mem_innerTimes_of_cut hcuts ht h)]
  exact SurfaceGluing.mfderiv_level_ne_zero T.isTangle_strands (hT e).transverse
    (mem_innerTimes_of_cut hcuts ht h) he

/-- The times over the cuts are isolated. -/
lemma eventually_mem_offCut {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ} (ht : t ∈ times c)
    (h : strandPos T c t ∉ G.offCut) : ∀ᶠ s in 𝓝[≠] t, strandPos T c s ∈ G.offCut := by
  obtain ⟨e, he, hev⟩ := SurfaceGluing.exists_band_of_notMem_offCut hb hcuts h
  have hin := mem_innerTimes_of_cut hcuts ht h
  have hx : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (strandPos T c) t :=
    ((contMDiffOn_strandPos c).contMDiffAt (mem_of_superset ((isOpen_innerTimes c).mem_nhds hin)
      (innerTimes_subset_times c))).mdifferentiableAt (by simp)
  have hl := SurfaceGluing.mdifferentiableAt_level ((b e).strip_subset_range 0 0 he)
  have hd : HasDerivAt ((b e).level ∘ strandPos T c)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ) (b e).level (strandPos T c t) (strandVelocity T c t) : ℝ) t := by
    have h2 := (hl.comp t hx).differentiableAt.hasDerivAt
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp t hl hx] at h2
    rw [strandVelocity_eq hin]
    exact h2
  filter_upwards [hd.eventually_ne (c := (b e).level (strandPos T c t))
    (mfderiv_level_strandVelocity_ne_zero hcuts hT ht h e he),
    (hx.continuousAt.eventually hev).filter_mono nhdsWithin_le_nhds] with s h₁ h₂
  by_contra hs
  exact h₁ (h₂ hs)

/-- The breaks of a tangle admissible at the cuts. -/
theorem isBreaks_cutBreaks : IsBreaks (cutBreaks G T) where
  finite c a a' := by
    have hends : (Sum.elim (fun _ => ∅) (fun _ => {0, 1}) c : Set ℝ).Finite := by
      cases c <;> simp
    rw [cutBreaks, union_inter_distrib_right]
    refine Finite.union ?_ (hends.subset inter_subset_left)
    by_contra hinf
    have hsub : {t ∈ times c | strandPos T c t ∉ G.offCut} ∩ Icc a a' ⊆ times c ∩ Icc a a' :=
      fun t ht => ⟨ht.1.1, ht.2⟩
    have hK : IsCompact (times c ∩ Icc a a') := by
      refine isCompact_Icc.inter_left ?_
      cases c
      exacts [isClosed_univ, isClosed_Icc]
    obtain ⟨t, ⟨htc, -⟩, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hK hsub
    have hfr := accPt_iff_frequently_nhdsNE.1 hacc
    by_cases hcut : strandPos T c t ∈ G.offCut
    · have h2 := (contMDiffOn_strandPos c).continuousOn t htc
        (G.isOpen_offCut.mem_nhds hcut)
      obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually
        ((eventually_nhdsWithin_iff.1 h2).filter_mono nhdsWithin_le_nhds)).exists
      exact hs.1.2 (hs' hs.1.1)
    · obtain ⟨s, hs, hs'⟩ := (hfr.and_eventually
        (eventually_mem_offCut hb hcuts hT htc hcut)).exists
      exact hs.1.2 hs'
  subset_times c := by
    rintro t (ht | ht)
    · exact ht.1
    · cases c
      · exact ht.elim
      · rcases ht with rfl | rfl <;> simp [times]
  mem_ends i := ⟨.inr (by simp), .inr (by simp)⟩
  mem_of_sameTime {c s c' s'} h hs' hs := by
    rcases hs with hs | hs
    · refine .inl ⟨hs', ?_⟩
      rw [strandPos, T.isTangle_strands.eq_of_sameTime h]
      exact hs.2
    · obtain ⟨rfl, k, rfl, hk⟩ := h
      rcases c with i | i
      · exact hs.elim
      · rw [hk rfl, Int.cast_zero, add_zero]
        exact .inr hs

omit hb hcuts hT in
/-- Inside a segment the tangle is off the cuts. -/
lemma strandPos_time_mem_offCut (hK : IsBreaks (cutBreaks G T)) (j : Segment (cutBreaks G T))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : strandPos T j.strand (j.time u) ∈ G.offCut :=
  by_contra fun h => j.time_notMem hK hu
    (.inl ⟨innerTimes_subset_times _ (j.time_mem_innerTimes hK hu), h⟩)

omit hb hcuts hT in
/-- A segment lifts to one piece as a smooth curve of framed points. -/
theorem exists_segment_lift (hK : IsBreaks (cutBreaks G T)) (j : Segment (cutBreaks G T)) :
    ∃ k, ∃ a : ℝ → FramedPoint (G.piece k).punctured,
      ContMDiffOn 𝓘(ℝ) thickeningModel.tangent ∞ a (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, G.framedProj k (a u) = T.strands j.strand (j.time u) := by
  have hmaps : MapsTo j.time (Icc 0 1) (times j.strand) := fun u hu =>
    j.Icc_subset_times hK (j.time_mem_Icc hK hu)
  have htime : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ j.time :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  exact G.exists_framed_lift (uniqueDiffOn_Icc zero_lt_one) Ioo_subset_Icc_self
    (by rw [closure_Ioo zero_ne_one]) (convex_Ioo 0 1) (nonempty_Ioo.2 zero_lt_one)
    (w := fun u => T.strands j.strand (j.time u))
    ((contMDiffOn_strands _).comp htime.contMDiffOn hmaps)
    fun u hu => strandPos_time_mem_offCut hK j hu

omit hb hT in
/-- An inner parameter of a lifted segment lies over the interior of the piece, an end one over
the boundary. -/
theorem lift_interior_boundary (hK : IsBreaks (cutBreaks G T)) (j : Segment (cutBreaks G T))
    {k : Fin G.numPieces} {q : FramedPoint (G.piece k).punctured} {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hq : G.framedProj k q = T.strands j.strand (j.time u)) :
    (u ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 2).IsInteriorPoint q.proj.1) ∧
      (u = 0 ∨ u = 1 → (𝓡∂ 2).IsBoundaryPoint q.proj.1) := by
  have hp : G.proj k q.proj.1 = strandPos T j.strand (j.time u) :=
    congrArg (fun p : FramedPoint S.punctured => p.proj.1) hq
  refine ⟨fun hu' => ?_, fun hu' => ?_⟩
  · by_contra hn
    have h1 := SurfaceGluing.isBoundaryPoint_proj
      (not_not.1 fun h => hn (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h))
      (hp ▸ strandPos_time_mem_offCut hK j hu')
    rw [hp] at h1
    have h2 := j.time_mem_innerTimes hK hu'
    revert h1 h2
    rcases j.strand with i | i <;> intro h1 h2
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (T.isTangleBand.loop_interior i _) h1
    · exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
        (T.isTangleBand.arc_interior i _ h2) h1
  · have hbr : j.time u ∈ cutBreaks G T j.strand := by
      rcases hu' with rfl | rfl
      · rw [j.time_zero]; exact j.start_mem
      · rw [j.time_one]; exact (j.stop_spec hK).1
    by_contra hn
    have hi := G.isInteriorPoint_proj (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 hn)
    rcases hbr with h | h
    · obtain ⟨c, hc⟩ : ∃ c, (G.proj k q.proj.1 : S.carrier) ∈ (G.cutArc c).inner := by
        rw [hp]
        simpa [SurfaceGluing.offCut] using h.2
      exact hn ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
        ((G.fibre_cut _ ⟨c, hc⟩).2 ⟨k, q.proj.1⟩ rfl))
    · rw [hp] at hi
      revert h hi
      generalize j.time u = t
      rcases j.strand with i | i <;> intro hi h
      · exact h.elim
      · refine ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 hi ?_
        rcases h with rfl | rfl
        exacts [T.isTangleBand.end_boundary i false, T.isTangleBand.end_boundary i true]

end Canon.Skein

end
