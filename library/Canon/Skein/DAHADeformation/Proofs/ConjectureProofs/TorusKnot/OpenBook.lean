/-
The thickened twice-punctured disc in the complement of the torus knot of type (4, 3).
-/
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDiscTrace
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.OpenBookPoint

/-!
# The thickened twice-punctured disc in the complement of the knot

`ConjectureProofs.DAHA.bookMap` sends a point `z` of the twice-punctured disc and a height `t` to
the point over `discRatio z` on the page `2 arctan t`.  It is an orientation preserving open
embedding, for a suitable orientation of the disc, onto the points of the complement of the knot
at which `w z̄` lies in the slit plane.

## Main definitions and results

* `ConjectureProofs.DAHA.bookMap`, `ConjectureProofs.DAHA.range_bookMap`.
* `ConjectureProofs.DAHA.exists_preserves_bookMap`.
-/

open Set Function Metric Knot.SphereTube Manifold3.UnknotSurgery Skein
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The unit sphere of four-space. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The model of the disc times the line. -/
private abbrev slabModel :=
  ModelWithCorners.prod (modelWithCornersSelf ℝ (ℝ × ℝ)) (modelWithCornersSelf ℝ ℝ)

/-- The complex coordinate of the plane. -/
def discPlane (p : ℝ × ℝ) : ℂ := ⟨p.1, p.2⟩

/-- The coordinate of a point of the twice-punctured disc. -/
theorem discPlane_mem (p : Canon.Skein.twicePuncturedDisc) :
    ‖discPlane p‖ < 4 ∧ discPlane p ≠ 2 ∧ discPlane p ≠ -2 := by
  obtain ⟨h, hne⟩ := p.2
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, mem_ofPred_eq] at h hne
  refine ⟨?_, fun e => hne.1 ?_, fun e => hne.2 ?_⟩
  · rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply]
    simp [discPlane]
    linarith
  · simpa [discPlane, Complex.ext_iff, Prod.ext_iff] using e
  · simpa [discPlane, Complex.ext_iff, Prod.ext_iff] using e

/-- The ratio of a point of the twice-punctured disc. -/
theorem discRatio_discPlane_mem (p : Canon.Skein.twicePuncturedDisc) :
    discRatio (discPlane p) ≠ 0 ∧ ‖discRatio (discPlane p)‖ < 1 ∧
      discRatio (discPlane p) ≠ 4 / 5 := by
  obtain ⟨h, h2, hm2⟩ := discPlane_mem p
  have h8 := add_eight_ne_zero h
  refine ⟨?_, norm_discRatio_lt h, ?_⟩
  · rw [discRatio, div_ne_zero_iff]
    exact ⟨fun e => hm2 (by linear_combination e / 2), h8⟩
  · rw [discRatio, Ne, div_eq_iff h8]
    exact fun e => h2 (by linear_combination (5 / 6 : ℂ) * e)

/-- A page of the open book. -/
theorem two_arctan_mem (t : ℝ) : 2 * Real.arctan t ∈ Ioo (-π) π :=
  ⟨by linarith [Real.neg_pi_div_two_lt_arctan t], by linarith [Real.arctan_lt_pi_div_two t]⟩

/-- The point over a point of the disc on a page, in the sphere. -/
def bookPoint (q : Canon.Skein.twicePuncturedDisc × ℝ) : S3 :=
  ⟨bookVec (discRatio (discPlane q.1)) (2 * Real.arctan q.2),
    bookVec_mem_sphere (discRatio_discPlane_mem q.1).1 (discRatio_discPlane_mem q.1).2.1 _⟩

/-- The thickened twice-punctured disc in the complement of the knot. -/
def bookMap (q : Canon.Skein.twicePuncturedDisc × ℝ) : knot43.complement :=
  ⟨bookPoint q, fun h => (discRatio_discPlane_mem q.1).2.2
    ((bookVec_mem_carrier_iff (discRatio_discPlane_mem q.1).1 (discRatio_discPlane_mem q.1).2.1 _
      (bookPoint q) rfl).1 h)⟩

/-- The coordinates of a point of the pages, in the plane. -/
def bookCoord (x : S3) : (ℝ × ℝ) × ℝ :=
  (((bookInv (x : EuclideanSpace ℝ (Fin 4))).1.re, (bookInv (x : EuclideanSpace ℝ (Fin 4))).1.im),
    (bookInv (x : EuclideanSpace ℝ (Fin 4))).2)

/-- The coordinates undo the map. -/
theorem bookCoord_bookMap (q : Canon.Skein.twicePuncturedDisc × ℝ) :
    bookCoord (bookMap q : S3) = ((q.1 : ℝ × ℝ), q.2) := by
  have h := discRatio_discPlane_mem q.1
  have e : bookInv (bookVec (discRatio (discPlane q.1)) (2 * Real.arctan q.2)) =
      (discPlane q.1, q.2) := by
    rw [bookInv_bookVec h.1 h.2.1 (two_arctan_mem q.2),
      discRatioInv_discRatio (discPlane_mem q.1).1, mul_div_cancel_left₀ _ (two_ne_zero' ℝ),
      Real.tan_arctan]
  show (((bookInv (bookVec _ _)).1.re, (bookInv (bookVec _ _)).1.im), (bookInv (bookVec _ _)).2) = _
  rw [e]
  rfl

/-- The map is injective. -/
theorem injective_bookMap : Injective bookMap := fun q q' h => by
  have e := bookCoord_bookMap q
  rw [h, bookCoord_bookMap q'] at e
  exact Prod.ext (Subtype.ext (congrArg Prod.fst e).symm) (congrArg Prod.snd e).symm

/-- The range is the set of points whose `w z̄` lies in the slit plane. -/
theorem range_bookMap :
    range bookMap = {x : knot43.complement |
      wCoord ((x : S3) : EuclideanSpace ℝ (Fin 4)) *
        conj (zCoord ((x : S3) : EuclideanSpace ℝ (Fin 4))) ∈ Complex.slitPlane} := by
  refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
  · rintro ⟨q, rfl⟩
    exact (bookVec_mem_slit (discRatio_discPlane_mem q.1).1 (discRatio_discPlane_mem q.1).2.1
      (two_arctan_mem q.2)).1
  · obtain ⟨v, hv0, hv1, hv5, hv⟩ := bookVec_bookInv (x : S3) hx x.2
    set p : ℝ × ℝ := ((discRatioInv v).re, (discRatioInv v).im)
    have hp : discPlane p = discRatioInv v := rfl
    have hn : ‖discPlane p‖ < 4 := hp ▸ norm_discRatioInv_lt hv1
    have hd : discRatio (discPlane p) = v := by rw [hp, discRatio_discRatioInv hv1]
    have hmem : p ∈ Canon.Skein.twicePuncturedDisc := by
      refine Canon.Skein.mem_twicePuncturedDisc_of ?_ (fun e => hv5 ?_) fun e => hv0 ?_
      · have h2 := pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
        rw [Complex.sq_norm, Complex.normSq_apply] at h2
        simp [discPlane] at h2
        linarith
      · rw [← hd, show discPlane p = 2 by
          rw [e]; apply Complex.ext <;> simp [discPlane]]
        norm_num [discRatio]
      · rw [← hd, show discPlane p = -2 by
          rw [e]; apply Complex.ext <;> simp [discPlane]]
        norm_num [discRatio]
    refine ⟨(⟨p, hmem⟩, (bookInv ((x : S3) : EuclideanSpace ℝ (Fin 4))).2), Subtype.ext
      (Subtype.ext ?_)⟩
    show bookVec (discRatio (discPlane p)) _ = _
    rw [hd]
    exact hv

/-- The pages depend smoothly on the point of the annulus and the page. -/
theorem contDiffAt_bookVec {v : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) (η : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => bookVec p.1 p.2) (v, η) := by
  obtain ⟨ha, hb⟩ := bookWeight_mem (norm_pos_iff.2 h0) h1
  have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) (v, η) := contDiffAt_fst.norm ℝ h0
  have hw : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => bookWeight ‖p.1‖) (v, η) :=
    hn.div (contDiffAt_const.sub (contDiffAt_const.mul hn)) (by linarith)
  have he : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => page p.2) (v, η) :=
    ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt
  have hu : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => phase p.1) (v, η) :=
    (contDiffAt_phase h0).comp (v, η) contDiffAt_fst
  have hz := (Complex.ofRealCLM.contDiff.contDiffAt.comp (v, η)
    ((contDiffAt_const.sub hw).sqrt (sub_pos.2 hb).ne')).mul (hu.mul (he.pow 3))
  have hw' := (Complex.ofRealCLM.contDiff.contDiffAt.comp (v, η)
    (hw.sqrt ha.ne')).mul (hu.mul (he.pow 4))
  rw [contDiffAt_euclidean]
  intro i
  fin_cases i
  · exact Complex.reCLM.contDiff.contDiffAt.comp (v, η) hz
  · exact Complex.imCLM.contDiff.contDiffAt.comp (v, η) hz
  · exact Complex.reCLM.contDiff.contDiffAt.comp (v, η) hw'
  · exact Complex.imCLM.contDiff.contDiffAt.comp (v, η) hw'

/-- The map is smooth. -/
theorem contMDiff_bookMap : ContMDiff slabModel (𝓡 3) ∞ bookMap := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  refine (ContMDiff.subtypeVal_comp_iff knot43.complement bookMap).1 ?_
  have h1 : ContMDiff slabModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun q : Canon.Skein.twicePuncturedDisc × ℝ =>
        bookVec (discRatio (discPlane q.1)) (2 * Real.arctan q.2) := fun q => by
    obtain ⟨h0, h1, -⟩ := discRatio_discPlane_mem q.1
    have h8 := add_eight_ne_zero (discPlane_mem q.1).1
    have hD : ContDiffAt ℝ ∞ discPlane ((q.1 : ℝ × ℝ)) := by
      rw [show discPlane = fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I from
        funext fun p => (Complex.mk_eq_add_mul_I p.1 p.2)]
      exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).contDiffAt
    have hf : ContDiffAt ℝ ∞ (fun p : (ℝ × ℝ) × ℝ =>
        (discRatio (discPlane p.1), 2 * Real.arctan p.2)) ((q.1 : ℝ × ℝ), q.2) := by
      refine ContDiffAt.prodMk ?_ (contDiff_const.mul
        (Real.contDiff_arctan.comp contDiff_snd)).contDiffAt
      have hp := hD.comp ((q.1 : ℝ × ℝ), q.2) (contDiffAt_fst (𝕜 := ℝ) (n := ∞))
      simp only [discRatio, div_eq_mul_inv]
      exact (((contDiffAt_const (c := (2 : ℂ))).mul hp).add (contDiffAt_const (c := (4 : ℂ)))).mul
        ((hp.add (contDiffAt_const (c := (8 : ℂ)))).inv h8)
    exact (ContDiffAt.comp (g := fun p : ℂ × ℝ => bookVec p.1 p.2) ((q.1 : ℝ × ℝ), q.2)
      (contDiffAt_bookVec h0 h1 _) hf).contMDiffAt.comp q
      (f := fun q : Canon.Skein.twicePuncturedDisc × ℝ => ((q.1 : ℝ × ℝ), q.2))
      (((contMDiff_subtype_val.comp contMDiff_fst).prodMk_space contMDiff_snd) q)
  exact ContMDiff.codRestrict_sphere h1 fun q => (bookPoint q).2

/-- The point of the annulus depends smoothly on a point with non-zero coordinates. -/
theorem contDiffAt_bookInv_fst {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ = 1) (hz0 : zCoord y ≠ 0)
    (hw0 : wCoord y ≠ 0) : ContDiffAt ℝ ∞ (fun y => (bookInv y).1) y := by
  have hw : ContDiffAt ℝ ∞ wCoord y := contDiff_wCoord.contDiffAt
  have hz : ContDiffAt ℝ ∞ zCoord y := contDiff_zCoord.contDiffAt
  have hr : ContDiffAt ℝ ∞ (fun y => ‖wCoord y‖ ^ 2) y := (hw.norm ℝ hw0).pow 2
  have hv := (Complex.ofRealCLM.contDiff.contDiffAt.comp y
    (((contDiffAt_const (c := (4 : ℝ))).mul hr).div
      ((contDiffAt_const (c := (1 : ℝ))).add ((contDiffAt_const (c := (3 : ℝ))).mul hr))
      (by positivity : (1 : ℝ) + 3 * ‖wCoord y‖ ^ 2 ≠ 0))).mul
    ((((contDiffAt_phase hz0).comp y hz).pow 4).mul
      ((Complex.conjCLE.contDiff.contDiffAt.comp y ((contDiffAt_phase hw0).comp y hw)).pow 3))
  have h2 : (2 : ℂ) - ((4 * ‖wCoord y‖ ^ 2 / (1 + 3 * ‖wCoord y‖ ^ 2) : ℝ) : ℂ) *
      (phase (zCoord y) ^ 4 * conj (phase (wCoord y)) ^ 3) ≠ 0 := by
    refine two_sub_ne_zero ?_
    have hr1 : ‖wCoord y‖ ^ 2 < 1 := by
      have := Manifold3.UnknotSurgery.norm_sq_eq y
      rw [hy] at this
      have : 0 < ‖zCoord y‖ ^ 2 := by positivity
      linarith
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, norm_phase hz0, norm_phase hw0,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), one_pow, one_pow, mul_one, mul_one,
      div_lt_one (by positivity)]
    linarith
  simp only [bookInv, discRatioInv, div_eq_mul_inv] at hv ⊢
  exact (((contDiffAt_const (c := (8 : ℂ))).mul hv).sub (contDiffAt_const (c := (4 : ℂ)))).mul
    (((contDiffAt_const (c := (2 : ℂ))).sub hv).inv h2)

/-- The coordinates are smooth on the range. -/
theorem contMDiffAt_bookCoord (q : Canon.Skein.twicePuncturedDisc × ℝ) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ bookCoord (bookMap q : S3) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨h0, h1, -⟩ := discRatio_discPlane_mem q.1
  set v := discRatio (discPlane q.1)
  set η := 2 * Real.arctan q.2
  obtain ⟨hs, harg⟩ := bookVec_mem_slit h0 h1 (two_arctan_mem q.2)
  set y := bookVec v η with hy
  have hw0 : wCoord y ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hs)
  have hz0 : zCoord y ≠ 0 := fun h => Complex.slitPlane_ne_zero hs (by rw [h, map_zero, mul_zero])
  have hw : ContDiffAt ℝ ∞ wCoord y := contDiff_wCoord.contDiffAt
  have hz : ContDiffAt ℝ ∞ zCoord y := contDiff_zCoord.contDiffAt
  have hg := hw.mul (Complex.conjCLE.contDiff.contDiffAt.comp y hz)
  have hl : ContDiffAt ℝ ∞ (fun y => (Complex.log (wCoord y * conj (zCoord y))).im / 2) y :=
    (Complex.imCLM.contDiff.contDiffAt.comp y
      (ContDiffAt.comp (g := Complex.log) y ((analyticAt_clog hs).contDiffAt.restrict_scalars ℝ)
        hg)).div_const 2
  have ht : Real.cos ((Complex.log (wCoord y * conj (zCoord y))).im / 2) ≠ 0 := by
    rw [Complex.log_im, harg]
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' <;>
      linarith [(two_arctan_mem q.2).1, (two_arctan_mem q.2).2]
  have hB : ContDiffAt ℝ ∞ (fun y =>
      (((bookInv y).1.re, (bookInv y).1.im), (bookInv y).2)) y := by
    have h3 := contDiffAt_bookInv_fst
      (mem_sphere_zero_iff_norm.1 (bookVec_mem_sphere h0 h1 η)) hz0 hw0
    exact ((Complex.reCLM.contDiff.contDiffAt.comp y h3).prodMk
      (Complex.imCLM.contDiff.contDiffAt.comp y h3)).prodMk
      (ContDiffAt.comp (g := Real.tan) y (Real.contDiffAt_tan.2 ht) hl)
  exact hB.contMDiffAt.comp (bookMap q : S3) ((contMDiff_coe_sphere (n := 3) (m := ∞)) _)

/-- The differential is injective. -/
theorem injective_mfderiv_bookMap (q : Canon.Skein.twicePuncturedDisc × ℝ) :
    Injective (mfderiv slabModel (𝓡 3) bookMap q) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set ι : Canon.Skein.twicePuncturedDisc × ℝ → (ℝ × ℝ) × ℝ := Prod.map Subtype.val id
  have hι : Injective (mfderiv slabModel slabModel ι q) := by
    rw [mfderiv_prodMap ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      mdifferentiableAt_id]
    refine Injective.prodMap ?_ fun _ _ h => by
      rwa [mfderiv_id] at h
    exact (Canon.ManifoldOrientation.bijective_differential_val _ q.1).1
  have hg : ContMDiffAt (𝓡 3) slabModel ∞ (fun x : knot43.complement => bookCoord (x : S3))
      (bookMap q) := by
    have h := (contMDiffAt_bookCoord q).comp (bookMap q) (contMDiff_subtype_val _)
    exact (ContMDiffAt.comp (g := (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)) (bookMap q)
        contDiff_fst.contMDiff.contMDiffAt h).prodMk
      (ContMDiffAt.comp (g := (Prod.snd : (ℝ × ℝ) × ℝ → ℝ)) (bookMap q)
        contDiff_snd.contMDiff.contMDiffAt h)
  have hc := mfderiv_comp q (g := fun x : knot43.complement => bookCoord (x : S3)) (f := bookMap)
    (hg.mdifferentiableAt (by simp)) (contMDiff_bookMap.mdifferentiableAt (by simp))
  rw [show (fun x : knot43.complement => bookCoord (x : S3)) ∘ bookMap = ι from
    funext bookCoord_bookMap] at hc
  rw [hc] at hι
  exact Injective.of_comp hι

/-- The differential is bijective. -/
theorem bijective_mfderiv_bookMap (q : Canon.Skein.twicePuncturedDisc × ℝ) :
    Bijective (mfderiv slabModel (𝓡 3) bookMap q) := by
  refine ⟨injective_mfderiv_bookMap q, ?_⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (show Module.finrank ℝ ((ℝ × ℝ) × ℝ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) by simp)
    (f := (mfderiv slabModel (𝓡 3) bookMap q).toLinearMap)).1 (injective_mfderiv_bookMap q)

/-- An orientation of the twice-punctured disc for which the map preserves orientation. -/
theorem exists_preserves_bookMap :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Canon.Skein.twicePuncturedDisc,
      (thickenedOrientation o).Preserves
        ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) bookMap := by
  have : PathConnectedSpace Canon.Skein.twicePuncturedDisc :=
    Canon.Skein.TwicePuncturedDisc.pathConnectedSpace_twicePuncturedDisc
  set o₀ := Manifold.Orientation.ofOther Canon.Skein.TwicePuncturedDisc.orientation
  set x₀ : Canon.Skein.twicePuncturedDisc × ℝ :=
    (⟨(0, 0), Canon.Skein.mem_twicePuncturedDisc_of (by norm_num) (by simp) (by simp)⟩, 0)
  have hall : ∀ o' : Manifold.Orientation (𝓡 3) knot43.complement,
      (thickenedOrientation o₀).PreservesAt o' bookMap x₀ →
      (thickenedOrientation o₀).Preserves o' bookMap := fun o' h x =>
    Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => (contMDiff_bookMap.of_le (by simp)).contMDiffAt)
      (fun y _ => bijective_mfderiv_bookMap y) (mem_univ x₀) h (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg (thickenedOrientation o₀)
    ((Manifold.sphereOrientation 3).restrictOpens knot43.complement)
    (bijective_mfderiv_bookMap x₀) with h | h
  · exact ⟨o₀, hall _ h⟩
  · refine ⟨-o₀, ?_⟩
    rw [thickenedOrientation, Manifold.Orientation.neg_prod, ← thickenedOrientation]
    have h' := Manifold.Orientation.preserves_neg_neg_iff.2 (hall _ h)
    rwa [Manifold.Orientation.neg_neg] at h'

end ConjectureProofs.DAHA

end
