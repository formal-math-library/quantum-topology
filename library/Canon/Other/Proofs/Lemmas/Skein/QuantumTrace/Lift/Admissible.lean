import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.NearParameter
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Lift.Arc

/-!
# Tangles with inverse images are admissible at the cuts

The inverse images have their ends at different heights over each boundary edge, framed upwards and
transverse to the boundary. So a tangle with an inverse image crosses the zero lines of bands in the
cuts transversally, upright and at different heights.

## Main results

* `Canon.Skein.isAdmissible_of_isPreimage`
-/

noncomputable section

open Set Filter Function Asymptotics
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {S : MarkedSurface} {G : SurfaceGluing S} {T : Tangle S.punctured} {ι : Type*}
  {b : ι → LevelBand S.punctured} {β : ∀ k, Tangle (G.piece k).punctured}

/-- Over a point of a tangle on a cut every point of a piece carries an end of an inverse image. -/
lemma exists_end_of_cut (h : G.IsPreimage T β) {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times c) {e : Fin G.numCuts}
    (he : (strandPos T c t : S.carrier) ∈ (G.cutArc e).inner) {k : Fin G.numPieces}
    {z : (G.piece k).punctured} (hz : G.proj k z = strandPos T c t) :
    ∃ p : (β k).End, ((β k).endPoint p).proj = (z, (T.strands c t).proj.2) ∧
      G.framedProj k ((β k).endPoint p) = T.strands c t := by
  obtain ⟨q, hq, hq'⟩ := SurfaceGluing.exists_framedProj_eq_over (T.strands c t) k z hz
  have hmem : q ∈ (β k).support := by
    rw [h k, mem_preimage, hq']
    rcases c with i | i
    exacts [.inl (mem_iUnion.2 ⟨i, mem_range_self t⟩),
      .inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)]
  obtain ⟨p, hp⟩ := (β k).exists_endPoint_of_mem_support hmem (by
    rw [hq]
    exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.2
      ((G.fibre_cut _ ⟨e, he⟩).2 ⟨k, z⟩ hz))
  exact ⟨p, hp ▸ hq, hp ▸ hq'⟩

/-- Some piece has an end over a point of a tangle on a cut. -/
lemma exists_piece_end_of_cut (h : G.IsPreimage T β) {c : Fin T.numLoops ⊕ Fin T.numArcs} {t : ℝ}
    (ht : t ∈ times c) {e : Fin G.numCuts}
    (he : (strandPos T c t : S.carrier) ∈ (G.cutArc e).inner) :
    ∃ k, ∃ p : (β k).End, G.framedProj k ((β k).endPoint p) = T.strands c t := by
  obtain ⟨⟨k, z⟩, hz⟩ := nonempty_of_ncard_ne_zero
    (s := {x : (Σ k, (G.piece k).punctured) | G.proj x.1 x.2 = strandPos T c t})
    (by rw [(G.fibre_cut _ ⟨e, he⟩).1]; norm_num)
  obtain ⟨p, -, hp⟩ := exists_end_of_cut h ht he (z := z) hz
  exact ⟨k, p, hp⟩

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
  (hcuts : ∀ x, (∀ e, x ∉ (b e).strip 0 0) → x ∈ G.offCut)
  (hzero : ∀ e, ∃ c, (b e).strip 0 0 ⊆
    (Subtype.val : S.punctured → S.carrier) ⁻¹' (G.cutArc c).inner)
include hb hcuts hzero

/-- An inverse image forces transversality at the zero lines in the cuts. -/
lemma isTransverseAt_of_isPreimage (h : G.IsPreimage T β) (e : ι) :
    IsTransverseAt (b e) 0 T.strands := by
  classical
  intro c t ht he hW
  obtain ⟨c₀, hc₀⟩ := hzero e
  have hcut : strandPos T c t ∉ G.offCut := fun hoff => hoff c₀ (hc₀ he)
  have hin := mem_innerTimes_of_cut hcuts ht hcut
  have hr := (b e).strip_subset_range 0 0 he
  obtain ⟨k, ⟨i, ee⟩, hp⟩ := exists_piece_end_of_cut h ht (hc₀ he)
  set r₀ := endTime ee
  have hr₀ : r₀ ∈ Icc (0 : ℝ) 1 := endTime_mem ee
  set Z := fun r => ((β k).arc i r).proj
  set q := fun r => G.thickProj k (Z r)
  have hq0 : q r₀ = (T.strands c t).proj :=
    congrArg (fun p : FramedPoint S.punctured => p.proj) hp
  have hqT : ∀ r ∈ Icc (0 : ℝ) 1, ∃ c', ∃ s ∈ times c', (T.strands c' s).proj = q r := by
    intro r hr'
    have hw : G.framedProj k ((β k).arc i r) ∈ T.support :=
      (h k).subset (.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hr'⟩))
    rcases hw with hw | hw
    · obtain ⟨l, s, hs⟩ := mem_iUnion.1 hw
      exact ⟨.inl l, s, trivial, congrArg (fun p : FramedPoint S.punctured => p.proj) hs⟩
    · obtain ⟨l, s, hs, hse⟩ := mem_iUnion.1 hw
      exact ⟨.inr l, s, hs, congrArg (fun p : FramedPoint S.punctured => p.proj) hse⟩
  have hZ : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ Z (Icc 0 1) := (β k).contMDiffOn_arcCurve i
  have hqs : ContMDiffOn 𝓘(ℝ) thickeningModel ∞ q (Icc 0 1) :=
    ((G.proj_contMDiff k).prodMap contMDiff_id : ContMDiff thickeningModel thickeningModel ∞
      (G.thickProj k)).comp_contMDiffOn hZ
  -- the parameter of the strand along the end of the piece
  let σ : ℝ → ℝ := fun r =>
    if hσ : ∃ s ∈ times c, |s - t| < 1 / 4 ∧ (T.strands c s).proj = q r then hσ.choose else t
  have hσ : ∀ r s, s ∈ times c → |s - t| < 1 / 4 → (T.strands c s).proj = q r → σ r = s := by
    intro r s hs hst hsq
    have hex : ∃ s ∈ times c, |s - t| < 1 / 4 ∧ (T.strands c s).proj = q r := ⟨s, hs, hst, hsq⟩
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    obtain ⟨-, l, hl, -⟩ := T.isTangle_strands.sameTime_of_proj_eq h1 hs (h3.trans hsq.symm)
    have hl1 : (l : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; linarith [(abs_lt.1 hst).2, (abs_lt.1 h2).1]
    have hl2 : ((-1 : ℤ) : ℝ) < l := by
      push_cast; linarith [(abs_lt.1 hst).1, (abs_lt.1 h2).2]
    have := Int.cast_lt.1 hl1
    have := Int.cast_lt.1 hl2
    obtain rfl : l = 0 := by omega
    simp only [σ, dif_pos hex]
    simpa using hl.symm
  have hev : ∀ δ > 0, ∀ᶠ r in 𝓝[Icc 0 1] r₀,
      |σ r - t| < δ ∧ (T.strands c (σ r)).proj = q r := by
    intro δ hδ
    have hnear : ∀ᶠ r in 𝓝[Icc 0 1] r₀, ∀ c', ∀ s' ∈ times c', (T.strands c' s').proj = q r →
        ∃ s ∈ times c, |s - t| < min δ (1 / 4) ∧ SameTime c' s' c s :=
      (show Tendsto q (𝓝[Icc 0 1] r₀) (𝓝 (T.strands c t).proj) from
        hq0 ▸ hqs.continuousOn r₀ hr₀).eventually
        (T.isTangle_strands.eventually_exists_near ht (lt_min hδ (by norm_num)))
    filter_upwards [hnear, self_mem_nhdsWithin] with r hr' hr01
    obtain ⟨c', s', hs', hsq⟩ := hqT r hr01
    obtain ⟨s, hs, hlt, hst⟩ := hr' c' s' hs' hsq
    have hsq' : (T.strands c s).proj = q r := by
      rw [← hsq, T.isTangle_strands.eq_of_sameTime hst]
    rw [hσ r s hs (hlt.trans_le (min_le_right _ _)) hsq']
    exact ⟨hlt.trans_le (min_le_left _ _), hsq'⟩
  have hσt : Tendsto σ (𝓝[Icc 0 1] r₀) (𝓝 t) :=
    Metric.tendsto_nhds.2 fun δ hδ => (hev δ hδ).mono fun r hr' => hr'.1
  -- both curves in the coordinates of the band
  set X := fun s => ((b e).coords (T.strands c s)).1
  set Q := fun r => (b e).thickInv (q r)
  have hXd : HasDerivAt X (coordVelocity (b e) (T.strands c) t) t :=
    (((b e).contDiffAt_coords_comp (T.isTangle_strands.contMDiffAt hin) hr).differentiableAt
      (by simp)).fst.hasDerivAt
  have hW0 : coordVelocity (b e) (T.strands c) t ≠ 0 :=
    (((b e).linearIndependent_curve_iff (T.isTangle_strands.contMDiffAt hin) hr).2
      (T.isTangle_strands.independent hin)).ne_zero 0
  have hQm : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℂ) Q (Icc 0 1) r₀ :=
    (((b e).contMDiffAt_thickInv (show (q r₀).1 ∈ (b e).range by rw [hq0]; exact hr)
      ).comp_contMDiffWithinAt r₀ (hqs r₀ hr₀)).mdifferentiableWithinAt (by simp)
  have hQd : DifferentiableWithinAt ℝ Q (Icc 0 1) r₀ :=
    mdifferentiableWithinAt_iff_differentiableWithinAt.1 hQm
  have heq : ∀ᶠ r in 𝓝[Icc 0 1] r₀, X (σ r) = Q r :=
    (hev 1 one_pos).mono fun r hr' => congrArg (b e).thickInv hr'.2
  have hQ0 : Q r₀ = X t := congrArg (b e).thickInv hq0
  have hX1 : HasDerivAt (fun s => (X s).1) 0 t :=
    (hasFDerivAt_fst.comp_hasDerivAt t hXd).congr_deriv hW
  have hzero' : HasDerivWithinAt (fun r => (Q r).1) 0 (Icc 0 1) r₀ := by
    rw [hasDerivWithinAt_iff_isLittleO]
    have h1 : (fun s => (X s).1 - (X t).1) =o[𝓝 t] fun s => s - t := by
      simpa using hX1.isLittleO
    have h2 : (fun s => s - t) =O[𝓝 t] fun s => X s - X t :=
      (hXd.hasFDerivAt.isTheta_sub (isClosedEmbedding_smul_left hW0).isInducing).2
    have h3 := ((h1.trans_isBigO h2).comp_tendsto hσt).trans_isBigO
      ((hQd.hasFDerivWithinAt.isBigO_sub).congr' (heq.mono fun r hr' => by
        show Q r - Q r₀ = X (σ r) - X t
        rw [hr', hQ0]) EventuallyEq.rfl)
    refine h3.congr' (heq.mono fun r hr' => ?_) EventuallyEq.rfl
    simp [hr', hQ0]
  -- the transversality of the end
  have hlev : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ) (b e).level (G.proj k (Z r₀).1) := by
    rw [show G.proj k (Z r₀).1 = (T.strands c t).proj.1 from congrArg Prod.fst hq0]
    exact SurfaceGluing.mdifferentiableAt_level hr
  have hd : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel Z (Icc 0 1) r₀ :=
    (hZ r₀ hr₀).mdifferentiableWithinAt (by simp)
  have hu := (uniqueDiffOn_Icc zero_lt_one r₀ hr₀).uniqueMDiffWithinAt
  have hpk := (G.proj_contMDiff k).mdifferentiableAt (x := (Z r₀).1) (by simp)
  have hL : mfderiv (𝓡∂ 2) 𝓘(ℝ) (b e).level (G.proj k (Z r₀).1)
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (Z r₀).1 (arcVelocity Z r₀).1) = (0 : ℝ) := by
    have hd1 : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (fun r => (Z r).1) (Icc 0 1) r₀ :=
      mdifferentiableAt_fst.comp_mdifferentiableWithinAt r₀ hd
    have h1 := mfderiv_comp_mfderivWithin r₀ (g := (b e).level ∘ G.proj k)
      (hlev.comp _ hpk) hd1 hu
    have h2 : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (((b e).level ∘ G.proj k) ∘ fun r => (Z r).1) (Icc 0 1)
        r₀ (1 : ℝ) = (0 : ℝ) := by
      rw [mfderivWithin_eq_fderivWithin]
      exact (DFunLike.congr_fun (hzero'.hasFDerivWithinAt.fderivWithin
        (uniqueDiffOn_Icc zero_lt_one r₀ hr₀)) (1 : ℝ)).trans (one_smul ℝ (0 : ℝ))
    rw [show (arcVelocity Z r₀).1 = _ from fst_mfderivWithin hd hu]
    refine Eq.trans ?_ ((DFunLike.congr_fun h1 (1 : ℝ)).symm.trans h2)
    rw [mfderiv_comp _ hlev hpk]
    rfl
  obtain ⟨e', he', hev'⟩ := SurfaceGluing.exists_band_of_notMem_offCut hb hcuts hcut
  obtain rfl : e' = e := by
    by_contra hne
    exact (hb hne).notMem_of_mem_left ((b e').strip_subset_range 0 0 he') hr
  have hbd : (𝓡∂ 2).IsBoundaryPoint (Z r₀).1 := (β k).isTangleBand.end_boundary i ee
  have hP : G.proj k (Z r₀).1 = strandPos T c t := congrArg Prod.fst hq0
  have hz1 : ∃ w : EuclideanSpace ℝ (Fin 2), mfderiv (𝓡∂ 2) 𝓘(ℝ) (b e').level
      (G.proj k (Z r₀).1) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G.proj k) (Z r₀).1 w) = (1 : ℝ) := by
    obtain ⟨x, hx⟩ := hr
    have hx' : (b e').toFun x = G.proj k (Z r₀).1 := hx.trans hP.symm
    obtain ⟨w, hw⟩ := (G.proj_orientation k (Z r₀).1).bijective.surjective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) (b e').toFun x (1, 0))
    refine ⟨w, ?_⟩
    erw [hw]
    have hc := mfderiv_comp x (hx'.symm ▸ hlev)
      (((b e').contMDiff x).mdifferentiableAt (by simp))
    rw [show (b e').level ∘ (b e').toFun = Prod.fst from funext (b e').level_toFun,
      mfderiv_eq_fderiv, fderiv_fst, hx'] at hc
    exact (DFunLike.congr_fun hc ((1, 0) : ℝ × ℝ)).symm
  obtain ⟨w, hw⟩ := hz1
  set v : EuclideanSpace ℝ (Fin 2) := (arcVelocity Z r₀).1
  have hv : v 0 ≠ 0 := (β k).isTangleBand.transverse i ee
  have hkill := G.mfderiv_mfderiv_proj_eq_zero hbd
    (hP ▸ SurfaceGluing.isInteriorPoint_of_notMem_offCut hcuts hcut) hlev (hP ▸ hev')
    (w - (w 0 / v 0) • v) (by simp [div_mul_cancel₀ _ hv])
  erw [map_sub, map_sub, map_smul, map_smul, hw, hL] at hkill
  exact one_ne_zero (α := ℝ) ((show (1 : ℝ) - (w 0 / v 0) * 0 = 0 from hkill).symm.trans
    (by ring) |>.symm)

variable (hover : ∀ (k : Fin G.numPieces) (x : (G.piece k).punctured) (c : Fin G.numCuts)
  (y : S.punctured), (𝓡∂ 2).IsBoundaryPoint x → (G.proj k x : S.carrier) ∈ (G.cutArc c).inner →
    (y : S.carrier) ∈ (G.cutArc c).inner →
      ∃ x', SameBoundaryEdge x x' ∧ G.proj k x' = y)
include hover

/-- A tangle with an inverse image is admissible at the zero lines of bands in the cuts. -/
theorem isAdmissible_of_isPreimage (h : G.IsPreimage T β) :
    IsAdmissible b (fun _ => 0) T.strands := fun e => by
  refine ⟨isTransverseAt_of_isPreimage hb hcuts hzero h e, fun c t ht he => ?_,
    fun c c' t ht t' ht' he he' hh => ?_⟩
  · obtain ⟨c₀, hc₀⟩ := hzero e
    obtain ⟨k, p, hp⟩ := exists_piece_end_of_cut h ht (hc₀ he)
    obtain ⟨a, ha, hv⟩ := (β k).isTangleBand.vertical p.1 p.2
    refine ⟨a, ha, ?_⟩
    rw [← hp, show (β k).endPoint p = ⟨((β k).endPoint p).proj,
      ((0 : EuclideanSpace ℝ (Fin 2)), a)⟩ from Bundle.TotalSpace.ext rfl (heq_of_eq hv),
      G.framedProj_vertical]
    rfl
  · obtain ⟨c₀, hc₀⟩ := hzero e
    obtain ⟨k, p, hp⟩ := exists_piece_end_of_cut h ht (hc₀ he)
    have hpp : G.proj k ((β k).endPoint p).proj.1 = strandPos T c t :=
      congrArg (fun q : FramedPoint S.punctured => q.proj.1) hp
    obtain ⟨x', hs, hx'⟩ := hover k _ c₀ (strandPos T c' t')
      ((β k).isTangleBand.end_boundary p.1 p.2) (hpp ▸ hc₀ he) (hc₀ he')
    obtain ⟨p', hp', hp''⟩ := exists_end_of_cut h ht' (hc₀ he') hx'
    obtain rfl : p = p' := by
      by_contra hne
      refine (β k).isTangleBand.heights_ne p p' hne (hp' ▸ hs) ?_
      show ((β k).endPoint p).proj.2 = ((β k).endPoint p').proj.2
      rw [hp', show ((β k).endPoint p).proj.2 = (T.strands c t).proj.2 from
        congrArg (fun q : FramedPoint S.punctured => q.proj.2) hp]
      exact hh
    exact T.isTangle_strands.sameTime_of_proj_eq ht ht'
      (congrArg (fun q : FramedPoint S.punctured => q.proj) (hp.symm.trans hp''))

end Canon.Skein

end
