/-
The meridian of the torus knot of type (4, 3) in the thickened twice-punctured disc.
-/
import Canon.Lemmas.Skein.CableVertical
import Canon.Lemmas.Skein.CurveClassInterior
import Canon.Lemmas.Skein.CurveLink
import Canon.Lemmas.Skein.KnotPairing.Pairing
import Canon.Lemmas.Skein.MeridianOperator.Existence
import Canon.Skein.DAHADeformation.Proofs.ConjectureProofs.TorusKnot.OpenBook

/-!
# The meridian is the small circle around the puncture

The bands over the circles of small radius around the puncture `2` of the twice-punctured disc
lie on the boundary tori of tubes of the knot, so the meridian multiplies by the class of such a
circle.

## Main results

* `ConjectureProofs.DAHA.meridian_map_bookMap`.
-/

open Set Function Metric Knot.SphereTube Manifold3.UnknotSurgery Skein Skein.QuantumTorus
open scoped Real ComplexConjugate Manifold ContDiff

noncomputable section

namespace ConjectureProofs.DAHA

/-- The unit sphere of four-space. -/
private abbrev S3 := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The Euclidean four-space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- A circle of the twice-punctured disc with centre on the real line. -/
def discCircle (c R : ℝ) : Set Canon.Skein.twicePuncturedDisc :=
  {p | ‖discPlane p - c‖ = R}

/-- The circle with centre `c` and radius `R` lies in the twice-punctured disc. -/
def IsDiscCircle (c R : ℝ) : Prop := 0 < R ∧ |c| + R < 4 ∧ |2 - c| ≠ R ∧ |-2 - c| ≠ R

/-- The loop around a circle of the disc. -/
def discLoop {c R : ℝ} (h : IsDiscCircle c R) :
    Canon.SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) Canon.Skein.twicePuncturedDisc :=
  Canon.Skein.TwicePuncturedDisc.circleCurve c R h.1 h.2.1 h.2.2.1 h.2.2.2

/-- The complex coordinate of a point of a circle. -/
theorem discPlane_circlePoint (c R s : ℝ) :
    discPlane (Canon.Skein.TwicePuncturedDisc.circlePoint c R s) = c + R * page (2 * π * s) := by
  apply Complex.ext <;>
    simp [discPlane, Canon.Skein.TwicePuncturedDisc.circlePoint, page, Complex.exp_re,
      Complex.exp_im]

/-- The loop runs over the circle. -/
theorem range_discLoop {c R : ℝ} (h : IsDiscCircle c R) :
    (discLoop h).range = discCircle c R := by
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨s, rfl⟩
    show ‖discPlane (Canon.Skein.TwicePuncturedDisc.circlePoint c R s) - c‖ = R
    rw [discPlane_circlePoint, add_sub_cancel_left, norm_mul, norm_page, mul_one,
      Complex.norm_real, Real.norm_of_nonneg h.1.le]
  · refine ⟨(discPlane p - c).arg / (2 * π), Subtype.ext ?_⟩
    have e := Complex.norm_mul_exp_arg_mul_I (discPlane p - c)
    rw [hp] at e
    have h1 : discPlane (Canon.Skein.TwicePuncturedDisc.circlePoint c R
        ((discPlane p - c).arg / (2 * π))) = discPlane p := by
      rw [discPlane_circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', page, e, add_sub_cancel]
    exact Prod.ext (congrArg Complex.re h1) (congrArg Complex.im h1)

/-- The class of a circle is the class of its vertical band. -/
theorem exists_framedLink_discCircle {c R : ℝ} (h : IsDiscCircle c R)
    (o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Canon.Skein.twicePuncturedDisc) (A : ℂˣ) :
    ∃ L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Canon.Skein.twicePuncturedDisc × ℝ),
      (L : Set (Canon.Skein.twicePuncturedDisc × ℝ)) = discCircle c R ×ˢ Icc (-1) 1 ∧
        curveClass o ℂ A (discCircle c R) = SkeinModule.mk (thickenedOrientation o) ℂ A L := by
  set γ := discLoop h
  obtain ⟨-, hK⟩ := isBandFamily_verticalBand_standard γ.contMDiff_toFun γ.periodic
    (fun t h0 => γ.immersion t (by rw [h0]; rfl)) γ.injective_mod
    fun t => BoundarylessManifold.isInteriorPoint
  rw [← range_discLoop h, curveClass_of_boundaryless]
  exact ⟨_, by
    show ((FramedLink.ofSet (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (range γ.toFun ×ˢ Icc (-1 : ℝ) 1) :
      FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Canon.Skein.twicePuncturedDisc × ℝ)) :
        Set (Canon.Skein.twicePuncturedDisc × ℝ)) = (range γ.toFun) ×ˢ Icc (-1 : ℝ) 1
    rw [hK, bandSet_verticalBand_const_const (fun _ : Fin 1 => γ.toFun) 0 one_pos, iUnion_const,
      zero_sub, zero_add], rfl⟩

/-- The pages have period `2π`. -/
theorem page_add_two_pi (η : ℝ) : page (η + 2 * π) = page η := by
  rw [page, page, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I, mul_one]

/-- A point determines its place on the annulus and its page. -/
theorem bookVec_injective {v v' : ℂ} (h0 : v ≠ 0) (h1 : ‖v‖ < 1) (h0' : v' ≠ 0) (h1' : ‖v'‖ < 1)
    {η η' : ℝ} (e : bookVec v η = bookVec v' η') : v = v' ∧ ∃ k : ℤ, η - η' = k * (2 * π) := by
  have hv : v = v' := by
    have h := bookInv_bookVec_fst h0 h1 η
    rw [e, bookInv_bookVec_fst h0' h1' η'] at h
    rw [← discRatio_discRatioInv h1, ← discRatio_discRatioInv h1', h]
  subst hv
  refine ⟨rfl, ?_⟩
  obtain ⟨ha, hb⟩ := bookWeight_mem (norm_pos_iff.2 h0) h1
  have hc := Complex.ofReal_ne_zero.2
    (mul_pos (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 (sub_pos.2 hb))).ne'
  have h := wCoord_mul_conj_bookVec h0 η
  rw [e, wCoord_mul_conj_bookVec h0 η'] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hc h).symm
  refine ⟨k, ?_⟩
  have hk' : η = η' + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  linarith

/-- The point of the open disc of radius `√2 ε` around `2` of the tube. -/
def meridianCoord (ε : ℝ) (w : ℂ) : ℂ := OpenPartialHomeomorph.univBall (2 : ℂ) (√2 * ε) w

variable {ε : ℝ}

/-- The points of the tube avoid the puncture `-2` and stay in the disc. -/
theorem meridianCoord_mem (hε : 0 < ε) (hε1 : ε ≤ 1) (w : ℂ) :
    meridianCoord ε w ∈ ball (2 : ℂ) (√2 * ε) ∧ discRatio (meridianCoord ε w) ≠ 0 ∧
      ‖discRatio (meridianCoord ε w)‖ < 1 := by
  have hr : 0 < √2 * ε := by positivity
  have hm : meridianCoord ε w ∈ ball (2 : ℂ) (√2 * ε) := by
    rw [meridianCoord, ← OpenPartialHomeomorph.univBall_target (E := ℂ) (2 : ℂ) hr]
    exact OpenPartialHomeomorph.map_source _ (by simp)
  have hs : √2 * ε < 2 := by
    nlinarith [Real.sqrt_two_lt_three_halves, Real.sqrt_nonneg 2]
  rw [mem_ball, dist_eq_norm] at hm
  have h4 : ‖meridianCoord ε w‖ < 4 := by
    have h := norm_add_le (meridianCoord ε w - 2) 2
    rw [sub_add_cancel, Complex.norm_ofNat] at h
    linarith
  refine ⟨by rwa [mem_ball, dist_eq_norm], ?_, norm_discRatio_lt h4⟩
  rw [discRatio, div_ne_zero_iff]
  refine ⟨fun e => ?_, add_eight_ne_zero h4⟩
  rw [show meridianCoord ε w = -2 by linear_combination e / 2] at hm
  norm_num at hm
  linarith

/-- The parametrisation of the tube of radius `ε`. -/
def meridianTubeVec (ε : ℝ) (p : ℝ × ℂ) : E4 := bookVec (discRatio (meridianCoord ε p.2)) p.1

/-- A tube of the knot lies over the disc of radius `√2 ε` around the puncture `2`. -/
theorem exists_meridianTube (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ T : Knot.Tube knot43, ∀ p, (T 0 p : E4) = meridianTubeVec ε p := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hr : 0 < √2 * ε := by positivity
  have hm := meridianCoord_mem hε hε1
  have h4 : ∀ w, ‖meridianCoord ε w‖ < 4 := fun w => by
    have h := (hm w).1
    rw [mem_ball, dist_eq_norm] at h
    have h' := norm_add_le (meridianCoord ε w - 2) 2
    rw [sub_add_cancel, Complex.norm_ofNat] at h'
    nlinarith [Real.sqrt_two_lt_three_halves, Real.sqrt_nonneg 2]
  have hmem : ∀ p, meridianTubeVec ε p ∈ S3 := fun p =>
    bookVec_mem_sphere (hm p.2).2.1 (hm p.2).2.2 _
  have hc : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (codRestrict (meridianTubeVec ε) _ hmem) := by
    refine ContMDiff.codRestrict_sphere (fun p => ContDiffAt.contMDiffAt ?_) hmem
    have hu : ContDiff ℝ ∞ fun p : ℝ × ℂ => meridianCoord ε p.2 :=
      OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd
    have hd : ContDiffAt ℝ ∞ (fun p : ℝ × ℂ => discRatio (meridianCoord ε p.2)) p := by
      simp only [discRatio, div_eq_mul_inv]
      exact ((contDiffAt_const.mul hu.contDiffAt).add contDiffAt_const).mul
        ((hu.contDiffAt.add contDiffAt_const).inv (add_eight_ne_zero (h4 p.2)))
    exact ContDiffAt.comp (g := fun q : ℂ × ℝ => bookVec q.1 q.2)
      (f := fun p : ℝ × ℂ => (discRatio (meridianCoord ε p.2), p.1)) p
      (contDiffAt_bookVec (hm p.2).2.1 (hm p.2).2.2 p.1) (hd.prodMk contDiffAt_fst)
  have hinj : ∀ p, Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (codRestrict (meridianTubeVec ε) _ hmem) p) := fun p => by
    -- a smooth left inverse near the point
    set ψ : E4 → ℝ × ℂ := fun y =>
      (p.1 + (Complex.log (wCoord y * conj (zCoord y) * conj (page p.1))).im,
        (OpenPartialHomeomorph.univBall (2 : ℂ) (√2 * ε)).symm (bookInv y).1)
    obtain ⟨hv0, hv1⟩ := (hm p.2).2
    set y := meridianTubeVec ε p
    set c : ℝ → ℝ := fun ρ => √(bookWeight ρ) * √(1 - bookWeight ρ)
    have hc0 : ∀ w, 0 < c ‖discRatio (meridianCoord ε w)‖ := fun w =>
      mul_pos (Real.sqrt_pos.2 (bookWeight_mem (norm_pos_iff.2 (hm w).2.1) (hm w).2.2).1)
        (Real.sqrt_pos.2 (sub_pos.2 (bookWeight_mem (norm_pos_iff.2 (hm w).2.1) (hm w).2.2).2))
    have hmul : ∀ q : ℝ × ℂ, wCoord (meridianTubeVec ε q) * conj (zCoord (meridianTubeVec ε q)) *
        conj (page p.1) =
          (c ‖discRatio (meridianCoord ε q.2)‖ : ℂ) * page (q.1 - p.1) := fun q => by
      rw [meridianTubeVec, wCoord_mul_conj_bookVec (hm q.2).2.1, mul_assoc]
      congr 1
      rw [page, page, page, ← Complex.exp_conj, ← Complex.exp_add]
      congr 1
      simp [sub_eq_add_neg, add_mul]
    have hne : wCoord y * conj (zCoord y) ≠ 0 := by
      rw [show y = bookVec _ p.1 from rfl, wCoord_mul_conj_bookVec hv0]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hc0 p.2).ne') (Complex.exp_ne_zero _)
    have hψ : ContDiffAt ℝ ∞ ψ y := by
      refine ContDiffAt.prodMk (contDiffAt_const.add ?_) ?_
      · have hg : ContDiffAt ℝ ∞ (fun y => wCoord y * conj (zCoord y) * conj (page p.1)) y :=
          ((contDiff_wCoord.mul (Complex.conjCLE.contDiff.comp contDiff_zCoord)).mul
            contDiff_const).contDiffAt
        refine Complex.imCLM.contDiff.contDiffAt.comp y
          (ContDiffAt.comp (g := Complex.log) y
            ((analyticAt_clog ?_).contDiffAt.restrict_scalars ℝ) hg)
        rw [hmul p, sub_self, page, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
        exact Complex.ofReal_mem_slitPlane.2 (hc0 p.2)
      · have h1 : (bookInv y).1 = meridianCoord ε p.2 := by
          rw [show y = bookVec _ p.1 from rfl, bookInv_bookVec_fst hv0 hv1,
            discRatioInv_discRatio (h4 p.2)]
        refine ContDiffAt.comp (g := (OpenPartialHomeomorph.univBall (2 : ℂ) (√2 * ε)).symm) y
          (OpenPartialHomeomorph.contDiffOn_univBall_symm.contDiffAt
            (isOpen_ball.mem_nhds (h1 ▸ (hm p.2).1))) ?_
        exact contDiffAt_bookInv_fst (mem_sphere_zero_iff_norm.1 (hmem p))
          (fun h => hne (by rw [h, map_zero, mul_zero])) (left_ne_zero_of_mul hne)
    have he : (fun q => ψ (meridianTubeVec ε q)) =ᶠ[nhds p] id := by
      have hev : ∀ᶠ q : ℝ × ℂ in nhds p, q.1 ∈ Ioo (p.1 - π) (p.1 + π) :=
        continuous_fst.continuousAt.preimage_mem_nhds
          (Ioo_mem_nhds (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
      filter_upwards [hev] with q hq
      refine Prod.ext ?_ ?_
      · show p.1 + _ = q.1
        rw [Complex.log_im, hmul q, Complex.arg_real_mul _ (hc0 q.2), page, Complex.arg_exp_mul_I,
          (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [hq.1], by linarith [hq.2]⟩]
        ring
      · show (OpenPartialHomeomorph.univBall (2 : ℂ) (√2 * ε)).symm _ = q.2
        rw [meridianTubeVec, bookInv_bookVec_fst (hm q.2).2.1 (hm q.2).2.2,
          discRatioInv_discRatio (h4 q.2), meridianCoord,
          OpenPartialHomeomorph.left_inv _ (by simp)]
    have hd := mfderiv_comp p (g := fun x : S3 => ψ (x : E4))
      (f := codRestrict (meridianTubeVec ε) _ hmem)
      ((ContMDiffAt.comp (g := ψ) (f := fun x : S3 => (x : E4))
        (codRestrict (meridianTubeVec ε) _ hmem p) hψ.contMDiffAt
        ((contMDiff_coe_sphere (n := 3) (m := ∞)) _)).mdifferentiableAt (by simp))
      (hc.mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (show ((fun x : S3 => ψ (x : E4)) ∘
      codRestrict (meridianTubeVec ε) _ hmem) =ᶠ[nhds p] id from he), mfderiv_id] at hd
    refine Injective.of_comp (f := mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (fun x : S3 => ψ (x : E4))
      (codRestrict (meridianTubeVec ε) _ hmem p)) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hd]
    exact fun _ _ h => h
  refine ⟨{
    toFun := fun _ => codRestrict (meridianTubeVec ε) _ hmem
    contMDiff' := fun _ => ?_
    periodic' := fun _ t w => Subtype.ext ?_
    mfderiv_injective' := fun _ p => ?_
    injective' := fun i j s t w w' h => ?_
    core' := fun i t => Subtype.ext ?_ }, fun _ => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hc
  · show bookVec _ (t + 2 * π) = bookVec _ t
    simp only [bookVec, page_add_two_pi]
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hinj p
  · obtain ⟨e, k, hk⟩ := bookVec_injective (hm w).2.1 (hm w).2.2 (hm w').2.1 (hm w').2.2
      (congrArg Subtype.val h)
    refine ⟨Subsingleton.elim i j, ?_, k, hk⟩
    have e' := congrArg discRatioInv e
    rw [discRatioInv_discRatio (h4 w), discRatioInv_discRatio (h4 w')] at e'
    exact (OpenPartialHomeomorph.univBall (2 : ℂ) (√2 * ε)).injOn (by simp) (by simp) e'
  · obtain rfl := Subsingleton.elim i 0
    show bookVec (discRatio (meridianCoord ε 0)) t = _
    rw [meridianCoord, OpenPartialHomeomorph.univBall_apply_zero, bookVec,
      ← ofCoords_zCoord_wCoord (knot43 0 t : E4), (coord_knot43 t).1, (coord_knot43 t).2]
    norm_num [discRatio, bookWeight, phase, page]

/-- **The meridian is the small circle around the puncture.** -/
theorem meridian_map_bookMap {o : Manifold.Orientation 𝓘(ℝ, ℝ × ℝ) Canon.Skein.twicePuncturedDisc}
    (ho : (thickenedOrientation o).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) bookMap)
    (A : ℂˣ) {ρ : symmetricSubalgebra A detForm →ₐ[ℂ] Module.End ℂ (KnotSkeinModule knot43 ℂ A)}
    (hρ : IsKnotPeripheralAction knot43 A ρ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L : FramedLink (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Canon.Skein.twicePuncturedDisc × ℝ))
    (hL : ∀ p ∈ (L : Set (Canon.Skein.twicePuncturedDisc × ℝ)), ε < ‖discPlane p.1 - 2‖) :
    ρ (threaded A detForm (1, 0))
        (SkeinModule.map (thickenedOrientation o)
          ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap
          (SkeinModule.mk (thickenedOrientation o) ℂ A L)) =
      SkeinModule.map (thickenedOrientation o)
        ((Manifold.sphereOrientation 3).restrictOpens knot43.complement) ℂ A bookMap
        (curveClass o ℂ A (discCircle 2 ε) * SkeinModule.mk (thickenedOrientation o) ℂ A L) := by
  obtain ⟨T₀, hT₀, h, rfl⟩ := hρ
  rw [peripheralAction_threaded]
  have hμ := isMeridianOperator_collarAction h ℂ A
  have hC : IsDiscCircle 2 ε := ⟨hε, by rw [abs_of_pos two_pos]; linarith,
    by simpa using hε.ne, by norm_num; linarith⟩
  obtain ⟨C, hCset, hCcl⟩ := exists_framedLink_discCircle hC o A
  have hd : Disjoint (Prod.fst '' (C : Set (Canon.Skein.twicePuncturedDisc × ℝ)))
      (Prod.fst '' (L : Set (Canon.Skein.twicePuncturedDisc × ℝ))) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
    rw [hCset] at hp
    have h1 : ‖discPlane p.1 - 2‖ = ε := by simpa [discCircle] using hp.1
    rw [← e] at h1
    exact (hL q hq).ne' h1
  have hdisj := LinkClass.disjoint_of_disjoint_fst hd
  rw [hCcl, SkeinAlgebra.mk_mul_mk_of_disjoint o ℂ A hd (FramedLink.coe_union hdisj),
    SkeinModule.map_mk contMDiff_bookMap injective_bookMap ho,
    SkeinModule.map_mk contMDiff_bookMap injective_bookMap ho]
  obtain ⟨T, hT⟩ := exists_meridianTube hε hε1
  have hball : ∀ w : ℂ, ‖meridianCoord ε w - 2‖ = √2 * ε * (‖w‖ / √(1 + ‖w‖ ^ 2)) := fun w => by
    rw [meridianCoord, OpenPartialHomeomorph.univBall, dif_pos (by positivity)]
    simp [OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply,
      abs_of_pos hε, abs_of_nonneg (Real.sqrt_nonneg 2),
      abs_of_pos (Real.sqrt_pos.2 (by positivity : (0 : ℝ) < 1 + ‖w‖ ^ 2))]
    field_simp
    simp
  have hpt : ∀ (q : Canon.Skein.twicePuncturedDisc × ℝ) (p : ℝ × ℂ),
      (bookMap q : S3) = T 0 p → meridianCoord ε p.2 = discPlane q.1 := fun q p e => by
    obtain ⟨_, h0, h1⟩ := meridianCoord_mem hε hε1 p.2
    have hm := meridianCoord_mem hε hε1 p.2
    obtain ⟨e', -⟩ := bookVec_injective (discRatio_discPlane_mem q.1).1
      (discRatio_discPlane_mem q.1).2.1 hm.2.1 hm.2.2 ((congrArg Subtype.val e).trans (hT p))
    have h4 : ‖meridianCoord ε p.2‖ < 4 := by
      have h := mem_ball.1 hm.1
      rw [dist_eq_norm] at h
      have h' := norm_add_le (meridianCoord ε p.2 - 2) 2
      rw [sub_add_cancel, Complex.norm_ofNat] at h'
      nlinarith [Real.sqrt_two_lt_three_halves, Real.sqrt_nonneg 2]
    have e'' := congrArg discRatioInv e'
    rw [discRatioInv_discRatio (discPlane_mem q.1).1, discRatioInv_discRatio h4] at e''
    exact e''.symm
  refine hμ T (π / 2) _ _ (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) ?_ ?_
  · rw [FramedLink.coe_map contMDiff_bookMap injective_bookMap ho, image_image]
    refine disjoint_left.2 ?_
    rintro x ⟨q, hq, rfl⟩ hx
    obtain ⟨i, p, ⟨-, hp⟩, e⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    have h1 := hball p.2
    rw [hpt q p e.symm] at h1
    have hp' : ‖p.2‖ ≤ 1 := mem_closedBall_zero_iff.1 hp
    have h2 : ‖p.2‖ / √(1 + ‖p.2‖ ^ 2) ≤ (√2)⁻¹ := by
      rw [div_le_iff₀ (by positivity), ← Real.sqrt_inv, ← Real.sqrt_mul (by norm_num)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg p.2])
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ √2 * ε)
    rw [← h1, mul_comm (√2) ε, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one] at h3
    exact (hL q hq).not_ge h3
  · rw [FramedLink.coe_map contMDiff_bookMap injective_bookMap ho,
      FramedLink.coe_map contMDiff_bookMap injective_bookMap ho, FramedLink.coe_union hdisj,
      image_union, image_union, union_comm, image_image, image_image, hCset]
    congr 1
    have hs2 : √2 * ε * (1 / √(1 + 1 ^ 2)) = ε := by
      rw [show (1 : ℝ) + 1 ^ 2 = 2 by norm_num]; field_simp
    ext x
    constructor
    · rintro ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain ⟨w, -, hw⟩ : ∃ w, w ∈ univ ∧ meridianCoord ε w = discPlane z := by
        have hb : discPlane z ∈ (OpenPartialHomeomorph.univBall (2 : ℂ) (√2 * ε)).target := by
          rw [OpenPartialHomeomorph.univBall_target _ (by positivity), mem_ball, dist_eq_norm]
          have hz' : ‖discPlane z - 2‖ = ε := by simpa [discCircle] using hz
          rw [hz']
          exact lt_mul_of_one_lt_left hε Real.one_lt_sqrt_two
        exact ⟨_, trivial, OpenPartialHomeomorph.right_inv _ hb⟩
      refine ⟨(2 * Real.arctan t, w), ⟨⟨?_, ?_⟩, ?_⟩, Subtype.ext ?_⟩
      · have := Real.arctan_mono ht.1
        rw [Real.arctan_neg, Real.arctan_one] at this
        linarith
      · have := Real.arctan_mono ht.2
        rw [Real.arctan_one] at this
        linarith
      · have h1 := hball w
        rw [hw] at h1
        have hz' : ‖discPlane z - 2‖ = ε := by simpa [discCircle] using hz
        rw [hz'] at h1
        rw [mem_sphere_zero_iff_norm]
        have h2 : ‖w‖ / √(1 + ‖w‖ ^ 2) * √2 = 1 := mul_left_cancel₀ hε.ne' (by linarith)
        rw [div_mul_eq_mul_div, div_eq_one_iff_eq (by positivity)] at h2
        have h3 := congrArg (· ^ 2) h2
        simp only [mul_pow, Real.sq_sqrt zero_le_two] at h3
        rw [Real.sq_sqrt (by positivity)] at h3
        nlinarith [norm_nonneg w]
      · rw [hT]
        show bookVec _ _ = bookVec _ _
        rw [hw]
    · rintro ⟨⟨s, w⟩, ⟨hs, hw⟩, rfl⟩
      have hn := hball w
      rw [mem_sphere_zero_iff_norm.1 hw, hs2] at hn
      have hm := meridianCoord_mem hε hε1 w
      have hmem : ((meridianCoord ε w).re, (meridianCoord ε w).im) ∈
          Canon.Skein.twicePuncturedDisc := by
        have := ((discLoop hC).toFun ((meridianCoord ε w - 2).arg / (2 * π))).2
        have e := Complex.norm_mul_exp_arg_mul_I (meridianCoord ε w - 2)
        rw [hn] at e
        have h1 : discPlane (Canon.Skein.TwicePuncturedDisc.circlePoint 2 ε
            ((meridianCoord ε w - 2).arg / (2 * π))) = meridianCoord ε w := by
          rw [discPlane_circlePoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', page, e]
          push_cast; ring
        rwa [← h1]
      refine ⟨(⟨_, hmem⟩, Real.tan (s / 2)), ⟨?_, ?_, ?_⟩, Subtype.ext ?_⟩
      · show ‖discPlane _ - ((2 : ℝ) : ℂ)‖ = ε
        rw [Complex.ofReal_ofNat]
        exact hn
      · rw [← Real.tan_pi_div_four, ← Real.tan_neg]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩ (by linarith [hs.1])
      · rw [← Real.tan_pi_div_four]
        exact Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2, Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by linarith [hs.2])
      · rw [hT]
        show bookVec _ (2 * Real.arctan (Real.tan (s / 2))) = bookVec _ s
        rw [Real.arctan_tan (by linarith [hs.1, Real.pi_pos]) (by linarith [hs.2, Real.pi_pos]),
          mul_div_cancel₀ _ (two_ne_zero' ℝ)]
        rfl

end ConjectureProofs.DAHA

end
