import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.ArcsPicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.BandSeams
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.DrawnBands
import Canon.Other.Proofs.Skein.ModelBox

/-!
# The arcs of a nesting in the cube

In the cube of the drawing the moved nesting consists of one arc for each present band, along which
the height is monotone, and the arcs together form the branches of the two nested pants.

## Main results

* `Canon.RoundPants.isOfArcs_viewedPicture`;
* `Canon.RoundPants.isBranched_viewedPicture`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open Skein (IsBranched RibbonPicture closedBox)
open Skein.RibbonExamples (framedPoint)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The preimage of an interval under a strictly monotone function that enters its inside is an
interval with more than one point. -/
private theorem exists_Icc_eq_preimage {f : ℝ → ℝ} {a b c d : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b))
    (h : ∃ t ∈ Icc a b, f t ∈ Ioo c d) :
    ∃ a' b', a' < b' ∧ Icc a' b' = {t | t ∈ Icc a b ∧ f t ∈ Icc c d} := by
  set S := {t | t ∈ Icc a b ∧ f t ∈ Icc c d}
  obtain ⟨t, ht, hfc⟩ := h
  have hclosed : IsCompact S :=
    isCompact_Icc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Icc)
      fun x hx ↦ hx.1
  have hord : S.OrdConnected := ⟨fun x hx y hy z hz ↦ by
    have hz' : z ∈ Icc a b := ⟨hx.1.1.trans hz.1, hz.2.trans hy.1.2⟩
    refine ⟨hz', ?_⟩
    rcases hm with hm | hm
    · exact ⟨hx.2.1.trans (hm.monotoneOn hx.1 hz' hz.1),
        (hm.monotoneOn hz' hy.1 hz.2).trans hy.2.2⟩
    · exact ⟨hy.2.1.trans (hm.antitoneOn hz' hy.1 hz.2),
        (hm.antitoneOn hx.1 hz' hz.1).trans hx.2.2⟩⟩
  have hS := eq_Icc_of_connected_compact (s := S)
    ⟨⟨t, ht, Ioo_subset_Icc_self hfc⟩, hord.isPreconnected⟩ hclosed
  refine ⟨sInf S, sSup S, lt_of_not_ge fun hle ↦ ?_, hS.symm⟩
  have hsub : S ⊆ {t} := fun x hx ↦ by
    have h1 := hS ▸ hx
    have h2 := hS ▸ (show t ∈ S from ⟨ht, Ioo_subset_Icc_self hfc⟩)
    exact le_antisymm (h1.2.trans (hle.trans h2.1)) (h2.2.trans (hle.trans h1.1))
  obtain ⟨U, hU, hUo, htU⟩ := mem_nhdsWithin.1 ((hf t ht) (Ioo_mem_nhds hfc.1 hfc.2))
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU t hUo
  obtain ⟨x, hx, hxt, hd⟩ : ∃ x ∈ Icc a b, x ≠ t ∧ dist x t < ε := by
    rcases ht.2.lt_or_eq with hlt | rfl
    · refine ⟨min b (t + ε / 2), ⟨le_min hab.le (by linarith [ht.1]), min_le_left _ _⟩, ?_, ?_⟩
      · exact (lt_min hlt (by linarith)).ne'
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (le_min hlt.le (by linarith)))]
        linarith [min_le_right b (t + ε / 2)]
    · refine ⟨max a (t - ε / 2), ⟨le_max_left _ _, max_le hab.le (by linarith)⟩, ?_, ?_⟩
      · exact (max_lt hab (by linarith)).ne
      · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 (max_le hab.le (by linarith)))]
        linarith [le_max_right a (t - ε / 2)]
  exact hxt (hsub ⟨hx, Ioo_subset_Icc_self (htU ⟨hball hd, hx⟩)⟩)

variable {σ : Bool} {k l p : ℤ}

theorem continuous_height (q : NestBand) : Continuous fun t ↦ movedCurve σ k l p q t 2 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
    (continuous_iff_continuousAt.2 fun s ↦ (hasDerivAt_movedCurve σ k l p q s).continuousAt)

/-- Along a band the height after the move is strictly monotone. -/
theorem strictMonoOn_height (q : NestBand) :
    StrictMonoOn (fun t ↦ movedCurve σ k l p q t 2) (Icc (bandLo q) (bandHi q)) ∨
      StrictAntiOn (fun t ↦ movedCurve σ k l p q t 2) (Icc (bandLo q) (bandHi q)) := by
  have hd : ∀ t, HasDerivAt (fun t ↦ movedCurve σ k l p q t 2) (movedSpeed σ k l p q t 2) t :=
    fun t ↦ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_movedCurve σ k l p q t)
  have hs : ∀ t ∈ Ioo (bandLo q) (bandHi q), bif strandRises (bandStrand σ q) then
      0 < movedSpeed σ k l p q t 2 else movedSpeed σ k l p q t 2 < 0 := fun t ht ↦
    movedSpeed_sign (Ioo_subset_Icc_self ht) fun b j e h1 e2 ↦ by
      subst e e2
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;>
        simp [arcAt, bandLo, bandHi] at h1 ht
  cases h : strandRises (bandStrand σ q) <;> simp only [h, cond_true, cond_false] at hs
  · refine .inr (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
      (continuous_height q).continuousOn (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ ?_)
    exact hs t (by rwa [interior_Icc] at ht)
  · refine .inl (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      (continuous_height q).continuousOn (fun t _ ↦ (hd t).hasDerivWithinAt) fun t ht ↦ ?_)
    exact hs t (by rwa [interior_Icc] at ht)

/-- Each band has a height inside the range of the box. -/
theorem exists_height_inside (q : NestBand) :
    ∃ t ∈ Icc (bandLo q) (bandHi q), movedCurve σ k l p q t 2 ∈ Ioo (7 / 50 : ℝ) (29 / 10) := by
  obtain ⟨L, U, hLU, hL, hU, hA, hB⟩ : ∃ L U : ℝ, L < U ∧ 7 / 50 ≤ L ∧ U ≤ 29 / 10 ∧
      (∃ t ∈ Icc (bandLo q) (bandHi q), movedCurve σ k l p q t 2 ≤ L) ∧
      ∃ t ∈ Icc (bandLo q) (bandHi q), U ≤ movedCurve σ k l p q t 2 := by
    rcases q with ⟨b | b, j⟩ | m
    · obtain ⟨hA, hB⟩ := outer_band_ends (σ := σ) (k := k) (l := l) (p := p) j
      refine ⟨max (max (seam j) (chainLo σ (.inl j))) (7 / 50), _, ?_, le_max_right _ _,
        min_le_right _ _, hA.imp fun t h ↦ ⟨h.1, h.2.trans (le_max_left _ _)⟩, hB⟩
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> cases σ <;>
        simp [seam, chainLo, chainHi, under, nestBottom, nestTop', squareHalf] <;> norm_num
    · obtain ⟨hA, hB⟩ := inner_band_ends (σ := σ) (k := k) (l := l) (p := p) j
      refine ⟨_, _, ?_, ?_, ?_, hA, hB⟩ <;>
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven j <;> simp <;> norm_num
    · obtain ⟨hA, hB⟩ := shell_band_ends (σ := σ) (k := k) (l := l) (p := p) m
      refine ⟨_, _, ?_, le_rfl, ?_, hA, hB⟩ <;>
        obtain rfl | rfl | rfl := fin_three m <;> simp <;> norm_num
  obtain ⟨t, ht, e⟩ := exists_height (z := (L + U) / 2)
    (hA.imp fun t h ↦ ⟨h.1, h.2.trans (by linarith)⟩)
    (hB.imp fun t h ↦ ⟨h.1, le_trans (by linarith) h.2⟩)
  exact ⟨t, ht, by constructor <;> linarith⟩

variable (σ k l p)

/-- The parameters of a band in the cube. -/
theorem exists_box_interval (q : NestBand) : ∃ ab : ℝ × ℝ, ab.1 < ab.2 ∧ ∀ t, t ∈ Icc ab.1 ab.2 ↔
    t ∈ Icc (bandLo q) (bandHi q) ∧ movedCurve σ k l p q t 2 ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  obtain ⟨a, b, hab, e⟩ := exists_Icc_eq_preimage (bandLo_lt_bandHi q)
    (continuous_height (σ := σ) (k := k) (l := l) (p := p) q).continuousOn (strictMonoOn_height q)
    (exists_height_inside q)
  exact ⟨(a, b), hab, fun t ↦ Set.ext_iff.1 e t⟩

/-- The first parameter of a band in the cube. -/
def boxStart (q : NestBand) : ℝ := (exists_box_interval σ k l p q).choose.1

/-- The length of the interval of the parameters of a band in the cube. -/
def boxLength (q : NestBand) : ℝ :=
  (exists_box_interval σ k l p q).choose.2 - boxStart σ k l p q

theorem boxLength_pos (q : NestBand) : 0 < boxLength σ k l p q :=
  sub_pos.2 (exists_box_interval σ k l p q).choose_spec.1

theorem mem_box_iff (q : NestBand) (t : ℝ) :
    t ∈ Icc (boxStart σ k l p q) (boxStart σ k l p q + boxLength σ k l p q) ↔
      t ∈ Icc (bandLo q) (bandHi q) ∧ movedCurve σ k l p q t 2 ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  rw [boxLength, add_sub_cancel]
  exact (exists_box_interval σ k l p q).choose_spec.2 t

/-- The parameter in the band of a parameter of its arc in the cube. -/
def boxTime (q : NestBand) (u : ℝ) : ℝ := boxStart σ k l p q + boxLength σ k l p q * u

theorem boxTime_mem {q : NestBand} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    boxTime σ k l p q u ∈ Icc (bandLo q) (bandHi q) ∧
      movedCurve σ k l p q (boxTime σ k l p q u) 2 ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  refine (mem_box_iff σ k l p q _).1 ⟨?_, ?_⟩ <;> simp only [boxTime] <;>
    nlinarith [hu.1, hu.2, boxLength_pos σ k l p q]

theorem exists_boxTime {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q))
    (hz : movedCurve σ k l p q t 2 ∈ Icc (7 / 50 : ℝ) (29 / 10)) :
    ∃ u ∈ Icc (0 : ℝ) 1, boxTime σ k l p q u = t := by
  obtain ⟨h0, h1⟩ := (mem_box_iff σ k l p q t).2 ⟨ht, hz⟩
  have hpos := boxLength_pos σ k l p q
  refine ⟨(t - boxStart σ k l p q) / boxLength σ k l p q,
    ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith)⟩, ?_⟩
  rw [boxTime, mul_div_cancel₀ _ hpos.ne']
  ring

theorem range_subset_box (z : ℝ) (hz : z ∈ Icc (7 / 50 : ℝ) (29 / 10)) :
    z ∈ Icc nestBottom nestTop' := by
  obtain ⟨h1, h2⟩ := hz
  simp only [nestBottom, nestTop', mem_Icc]
  constructor <;> linarith

/-- A point of a band is in the cube of the drawing exactly if its height is in the range. -/
theorem viewedCurve_mem_closedBox {q : NestBand} {t : ℝ} (ht : t ∈ Icc (bandLo q) (bandHi q)) :
    viewedCurve σ k l p q t ∈ closedBox ↔
      movedCurve σ k l p q t 2 ∈ Icc (7 / 50 : ℝ) (29 / 10) := by
  refine ⟨fun h ↦ ?_, fun h i ↦ ?_⟩
  · have := abs_le.1 (h 1)
    rw [viewedCurve_one] at this
    exact (viewY_mem_iff).1 this
  · obtain rfl | rfl | rfl := fin_three i
    · exact (viewedCurve_eq_strandPoint ht (range_subset_box _ h)).2.2.le
    · rw [viewedCurve_one]
      exact abs_le.2 (viewY_mem_iff.2 h)
    · simp [(viewed_plane σ k l p q t).1]

variable (r : ℕ) [r.AtLeastTwo]

/-- The bands that are present. -/
abbrev PresentBand : Type := {q : NestBand // bandDegree σ k l p q ≠ 0}

/-- The arc of a band in the cube. -/
def boxArc (q : PresentBand σ k l p) (u : ℝ) : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  framedPoint (viewedCurve σ k l p q.1 (boxTime σ k l p q.1 u))
    (viewedField σ k l p q.1 (boxTime σ k l p q.1 u))

theorem hasDerivAt_boxArc (q : PresentBand σ k l p) (u : ℝ) :
    HasDerivAt (fun u ↦ (boxArc σ k l p q u).proj)
      (boxLength σ k l p q.1 •
        viewedSpeed σ k l p q.1 (boxTime σ k l p q.1 u)) u :=
  (hasDerivAt_viewedCurve σ k l p q.1 _).scomp u
    (((hasDerivAt_id' u).const_mul _).const_add _ |>.congr_deriv (mul_one _))

/-- The arc of a present band in the cube consists of the decorated points of the band there. -/
theorem mem_strandRibbon_boxArc (q : PresentBand σ k l p)
    {d : Skein.RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3} :
    d ∈ RibbonPicture.strandRibbon (boxArc σ k l p q) (Icc 0 1) (bandColour σ k l p r q.1) ↔
      (∃ t ∈ Icc (bandLo q.1) (bandHi q.1), ∃ a : ℝ, 0 < a ∧
        d = (framedPoint (viewedCurve σ k l p q.1 t) (viewedField σ k l p q.1 t),
          framedPoint (viewedCurve σ k l p q.1 t) (a • viewedSpeed σ k l p q.1 t),
          bandColour σ k l p r q.1)) ∧ d.framed.proj ∈ closedBox := by
  have hv : ∀ u ∈ Icc (0 : ℝ) 1,
      ((tangentMapWithin 𝓘(ℝ) (𝓡 3) (fun v ↦ (boxArc σ k l p q v).proj) (Icc 0 1)
        ⟨u, (1 : ℝ)⟩).2 : E3) =
        boxLength σ k l p q.1 •
          viewedSpeed σ k l p q.1 (boxTime σ k l p q.1 u) := fun u hu ↦
    Skein.RibbonExamples.velocityWithin_eq _ (hasDerivAt_boxArc σ k l p q u) hu
  have hpos := boxLength_pos σ k l p q.1
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, a, ha, rfl⟩
    obtain ⟨ht, hz⟩ := boxTime_mem σ k l p (q := q.1) hu
    refine ⟨⟨_, ht, a * _, mul_pos ha hpos, ?_⟩, (viewedCurve_mem_closedBox σ k l p ht).2 hz⟩
    rw [hv u hu]
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact smul_smul _ _ _
  · rintro ⟨⟨t, ht, a, ha, rfl⟩, hbox⟩
    obtain ⟨u, hu, rfl⟩ := exists_boxTime σ k l p ht ((viewedCurve_mem_closedBox σ k l p ht).1 hbox)
    refine ⟨u, hu, a / _, div_pos ha hpos, ?_⟩
    rw [hv u hu]
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext rfl (heq_of_eq ?_)) rfl)
    exact ((smul_smul _ _ _).trans (congrArg (· • viewedSpeed σ k l p q.1 (boxTime σ k l p q.1 u))
      (div_mul_cancel₀ _ hpos.ne'))).symm

/-- The ribbons of the cube are those of the arcs of the present bands. -/
theorem ribbons_box :
    ((viewedPicture σ k l p r).restrict closedBox).ribbons =
      ⋃ q : PresentBand σ k l p,
        RibbonPicture.strandRibbon (boxArc σ k l p q) (Icc 0 1) (bandColour σ k l p r q.1) := by
  refine Set.ext fun d ↦ ⟨fun ⟨hd, hbox⟩ ↦ ?_, fun hd ↦ ?_⟩
  · obtain ⟨q, hq, h⟩ := (mem_ribbons_viewedPicture σ k l p r).1 hd
    exact mem_iUnion.2 ⟨⟨q, hq⟩, (mem_strandRibbon_boxArc σ k l p r ⟨q, hq⟩).2 ⟨h, hbox⟩⟩
  · obtain ⟨q, hd⟩ := mem_iUnion.1 hd
    obtain ⟨h, hbox⟩ := (mem_strandRibbon_boxArc σ k l p r q).1 hd
    exact ⟨(mem_ribbons_viewedPicture σ k l p r).2 ⟨q.1, q.2, h⟩, hbox⟩

/-- Bands that meet in the drawing have one field there. -/
theorem viewedField_eq {q q' : PresentBand σ k l p} {t t' : ℝ}
    (ht : t ∈ Icc (bandLo q.1) (bandHi q.1)) (ht' : t' ∈ Icc (bandLo q'.1) (bandHi q'.1))
    (h : viewedCurve σ k l p q.1 t = viewedCurve σ k l p q'.1 t') :
    viewedField σ k l p q.1 t = viewedField σ k l p q'.1 t' := by
  have e := (nestMove σ).injective (bijective_boxView.1 h)
  rw [viewedField, viewedField, bandField_eq_of_curve_eq q.2 q'.2 ht ht' e, e]

/-- In the cube the picture consists of arcs. -/
theorem isOfArcs_viewedPicture : ((viewedPicture σ k l p r).restrict closedBox).IsOfArcs := by
  refine RibbonPicture.isOfArcs_of_finite (b := boxArc σ k l p)
    (x := fun q : PresentBand σ k l p ↦ bandColour σ k l p r q.1) (fun q ↦ ?_)
    (fun q q' u hu v hv e ↦ ?_) (ribbons_box σ k l p r)
  · have h : ContDiff ℝ ∞ (boxTime σ k l p q.1) := by unfold boxTime; fun_prop
    exact (Skein.RibbonExamples.contMDiff_framedPoint ((contDiff_viewedCurve σ k l p q.1).comp h)
      ((contDiff_viewedField σ k l p q.1).comp h)).contMDiffOn
  · change viewedCurve σ k l p q.1 (boxTime σ k l p q.1 u) =
      viewedCurve σ k l p q'.1 (boxTime σ k l p q'.1 v) at e
    rw [boxArc, boxArc, e,
      viewedField_eq σ k l p (boxTime_mem σ k l p hu).1 (boxTime_mem σ k l p hv).1 e]

theorem rank_injective : Injective (rank σ) := by
  cases σ <;> unfold Injective <;> decide

/-- In the cube the picture is made of the branches of the strands that are present. -/
theorem isBranched_viewedPicture :
    IsBranched ((viewedPicture σ k l p r).restrict closedBox) (nestBranch σ k l p r) := by
  refine IsBranched.of_arcs (ribbons_box σ k l p r) (continuousOn_nestBranch σ k l p r)
    (fun s y _ ↦ nestBranch_point_one σ k l p r s y) (fun q u hu ↦ ?_) (fun s y hy ↦ ?_)
    (fun q u hu ↦ ?_) fun q u hu j y hy e v hv ↦ ?_
  · obtain ⟨ht, hz⟩ := boxTime_mem σ k l p (q := q.1) hu
    obtain ⟨h1, h2, -⟩ := viewedCurve_eq_strandPoint ht (range_subset_box _ hz)
    refine ⟨⟨bandStrand σ q.1, by rw [strandDegree_bandStrand]; exact q.2⟩, _, ⟨?_, ?_⟩, h1.symm⟩
    · exact max_le (viewY_mem_iff.2 hz).1 (strictAnti_viewY.antitone h2.2)
    · exact le_min (viewY_mem_iff.2 hz).2 (strictAnti_viewY.antitone h2.1)
  · obtain ⟨hlo, hbox⟩ := mem_nestBranch σ k l p r hy
    obtain ⟨q, hq, t, ht, e⟩ := exists_band_param (σ := σ) (k := k) (l := l) (p := p) hlo hbox
    have hd : bandDegree σ k l p q ≠ 0 := by rw [← strandDegree_bandStrand, hq]; exact s.2
    obtain ⟨u, hu, rfl⟩ := exists_boxTime σ k l p ht (e.symm ▸ hbox)
    refine ⟨⟨q, hd⟩, u, hu, ?_⟩
    show viewedCurve σ k l p q (boxTime σ k l p q u) = _
    rw [(viewedCurve_eq_strandPoint ht (range_subset_box _ (e.symm ▸ hbox))).1, hq, e,
      viewY_preHeight]
    rfl
  · obtain ⟨ht, hz⟩ := boxTime_mem σ k l p (q := q.1) hu
    refine ⟨_, hasDerivAt_boxArc σ k l p q u, (viewed_plane σ k l p q.1 _).2, ?_⟩
    have hpos := boxLength_pos σ k l p q.1
    have := mul_pos hpos (viewed_left σ k l p ht)
    simp [boxArc]
    linarith
  · obtain ⟨ht, hz⟩ := boxTime_mem σ k l p (q := q.1) hu
    obtain ⟨h1, h2, -⟩ := viewedCurve_eq_strandPoint ht (range_subset_box _ hz)
    set z := movedCurve σ k l p q.1 (boxTime σ k l p q.1 u) 2
    let s : PresentStrand σ k l p := ⟨bandStrand σ q.1, by rw [strandDegree_bandStrand]; exact q.2⟩
    change viewedCurve σ k l p q.1 (boxTime σ k l p q.1 u) = (nestBranch σ k l p r j).point y at e
    have hzy : viewY z = y := by
      rw [← viewedCurve_one, e, nestBranch_point_one]
    have hjz : chainLo σ j.1 < z ∧ z < chainHi j.1 := by
      have l := (le_max_right _ _).trans_lt hy.1
      have h := hy.2.trans_le (min_le_right _ _)
      rw [← hzy] at l h
      exact ⟨strictAnti_viewY.lt_iff_gt.1 h, strictAnti_viewY.lt_iff_gt.1 l⟩
    have hys : y ∈ Icc (nestBranch σ k l p r s).lo (nestBranch σ k l p r s).hi := by
      rw [← hzy]
      exact ⟨max_le (viewY_mem_iff.2 hz).1 (strictAnti_viewY.antitone h2.2),
        le_min (viewY_mem_iff.2 hz).2 (strictAnti_viewY.antitone h2.1)⟩
    have hpz : preHeight y = z := by rw [← hzy, preHeight_viewY]
    have hsj : s = j := by
      by_contra hne
      have hp : (nestBranch σ k l p r s).point y = (nestBranch σ k l p r j).point y := by
        rw [← e, h1, hzy]
        rfl
      rcases lt_trichotomy (rank σ s.1) (rank σ j.1) with h | h | h
      · refine (nestBranch_lt (r := r) h (Ioo_subset_Icc_self hy) hys fun _ ↦ ?_).ne
          (congrArg (· 0) hp.symm)
        rw [hpz]
        exact hjz.2
      · exact hne (Subtype.ext (rank_injective σ h))
      · refine (nestBranch_lt (r := r) h hys (Ioo_subset_Icc_self hy) fun he ↦ ?_).ne
          (congrArg (· 0) hp)
        rw [hpz]
        rcases he with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;> rw [e2] at hjz <;>
          simp [chainHi] at hjz ⊢ <;> linarith [hjz.2]
    subst hsj
    refine ⟨(strandColour_bandStrand σ k l p r q.1).symm, ?_⟩
    rw [hv.unique (hasDerivAt_boxArc σ k l p q u), PiLp.smul_apply, smul_eq_mul, viewedSpeed_one]
    have hpos := boxLength_pos σ k l p q.1
    have hsgn := movedSpeed_sign (σ := σ) (k := k) (l := l) (p := p) ht fun b i e3 h3 e4 ↦ by
      have hb : bandCurve σ k l p q.1 (boxTime σ k l p q.1 u) 2 =
          bif b then 3 / 8 else 3 / 2 := by
        rw [e4, e3]
        cases b <;> simp [bandCurve, core, inner_shrink_eq, h3, coreZ, bend] <;> norm_num
      rw [show z = bif b then 3 / 8 else 3 / 2 from
        (movedCurve_two_middle ht (.inl (by rw [hb]; cases b <;> norm_num))).trans hb] at hjz
      have : chainHi (bandStrand σ q.1) = bif b then 3 / 8 else 3 / 2 := by
        rw [e3]
        obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := fin_seven i <;>
          simp [arcAt] at h3 <;> cases b <;> cases σ <;>
          simp [bandStrand, chainHi] <;> norm_num
      exact hjz.2.ne this.symm
    simp only [nestBranch, s]
    cases h : strandRises (bandStrand σ q.1) <;> simp [h] at hsgn ⊢ <;> nlinarith

end Canon.RoundPants
