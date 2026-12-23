import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Net
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarArcBall

/-!
# The ball with the arc that closes the net

The unit ball with the arc that runs along the radii at its two ends, the inverse image of the
arc outside the large sphere, framed to its left in the plane, is a ball with one arc.

## Main results

* `Canon.PantsShell.exists_isUnitBall_ballCurve`
-/

noncomputable section

open Set Filter Function Metric Complex
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace Canon.PantsShell

open DecoratedSurface (gradingSphere)

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### The arc -/

theorem contDiff_capAngle : ContDiff ℝ ∞ capAngle :=
  (contDiff_const.sub contDiff_const).sub (contDiff_const.mul RoundPants.contDiff_step)

theorem contDiff_ballCurve : ContDiff ℝ ∞ ballCurve :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub RoundPants.contDiff_bend)).mul
    ((Complex.ofRealCLM.contDiff.comp contDiff_capAngle).mul contDiff_const).cexp

theorem capAngle_mem (t : ℝ) :
    capAngle t ∈ Icc BallArc.halfAngle (Real.pi - BallArc.halfAngle) := by
  obtain ⟨h0, h1⟩ := RoundPants.step_mem t
  have := BallArc.halfAngle_le
  unfold capAngle
  constructor <;> nlinarith

theorem norm_ballCurve {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖ballCurve t‖ = 1 - RoundPants.bend t := by
  have := (RoundPants.bend_mem ht).2
  rw [ballCurve, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith)]

theorem im_ballCurve_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (ballCurve t).im := by
  obtain ⟨h0, h1⟩ := capAngle_mem t
  have := BallArc.halfAngle_pos
  have := (RoundPants.bend_mem ht).2
  rw [ballCurve, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  exact mul_pos (by linarith) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))

theorem slicePoint_ballCurve_zero : slicePoint (ballCurve 0) = BallArc.point 0 := by
  have ha : capAngle 0 = Real.pi - BallArc.halfAngle := by simp [capAngle]
  have hb : ballCurve 0 = ⟨-4 / 5, 3 / 5⟩ := by
    apply Complex.ext <;>
      simp only [ballCurve, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ha, Real.cos_pi_sub,
        Real.sin_pi_sub, BallArc.sin_halfAngle, BallArc.cos_halfAngle,
        RoundPants.bend_of_le (show (0 : ℝ) ≤ 3 / 10 by norm_num)] <;>
      norm_num
  rw [BallArc.point_zero, hb]
  ext i
  fin_cases i <;> simp

theorem slicePoint_ballCurve_one : slicePoint (ballCurve 1) = BallArc.point 1 := by
  have ha : capAngle 1 = BallArc.halfAngle := by simp [capAngle]; ring
  have hb : ballCurve 1 = ⟨4 / 5, 3 / 5⟩ := by
    apply Complex.ext <;>
      simp only [ballCurve, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, ha, BallArc.sin_halfAngle,
        BallArc.cos_halfAngle, RoundPants.bend_of_ge (show (7 : ℝ) / 10 ≤ 1 by norm_num)] <;>
      norm_num
  rw [BallArc.point_one, hb]
  ext i
  fin_cases i <;> simp

theorem ballCurve_of_le {t : ℝ} (h : t ≤ 3 / 10) : ballCurve t = (1 - t) • ballCurve 0 := by
  simp [ballCurve, capAngle, RoundPants.bend_of_le h, RoundPants.step_of_le h,
    RoundPants.bend_of_le (show (0 : ℝ) ≤ 3 / 10 by norm_num)]

theorem ballCurve_of_ge {t : ℝ} (h : 7 / 10 ≤ t) : ballCurve t = t • ballCurve 1 := by
  simp [ballCurve, capAngle, RoundPants.bend_of_ge h, RoundPants.step_of_ge h,
    RoundPants.bend_of_ge (show (7 : ℝ) / 10 ≤ 1 by norm_num)]

theorem deriv_ballCurve_zero : deriv ballCurve 0 = -ballCurve 0 := by
  have e : ballCurve =ᶠ[𝓝 0] fun t : ℝ ↦ (1 - t) • ballCurve 0 :=
    (eventually_le_nhds (by norm_num : (0 : ℝ) < 3 / 10)).mono fun t ht ↦ ballCurve_of_le ht
  exact ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const (ballCurve 0)).congr_of_eventuallyEq
    e).deriv.trans (neg_one_smul ℝ _)

theorem deriv_ballCurve_one : deriv ballCurve 1 = ballCurve 1 := by
  have e : ballCurve =ᶠ[𝓝 1] fun t : ℝ ↦ t • ballCurve 1 :=
    (eventually_ge_nhds (by norm_num : (7 : ℝ) / 10 < 1)).mono fun t ht ↦ ballCurve_of_ge ht
  exact (((hasDerivAt_id' (1 : ℝ)).smul_const (ballCurve 1)).congr_of_eventuallyEq
    e).deriv.trans (one_smul ℝ _)

theorem injOn_ballCurve : InjOn ballCurve (Icc 0 1) := fun s hs t ht h ↦ by
  have hb : RoundPants.bend s = RoundPants.bend t := by
    have := congrArg norm h
    rwa [norm_ballCurve hs, norm_ballCurve ht, sub_right_inj] at this
  have hr : (0 : ℝ) < 1 - RoundPants.bend t := by linarith [(RoundPants.bend_mem ht).2]
  have ha : capAngle s = capAngle t := by
    have hre := congrArg Complex.re h
    simp only [ballCurve, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hb] at hre
    have hmem : ∀ x, capAngle x ∈ Icc (0 : ℝ) Real.pi := fun x ↦ by
      obtain ⟨h0, h1⟩ := capAngle_mem x
      have := BallArc.halfAngle_pos
      constructor <;> linarith
    exact Real.injOn_cos (hmem s) (hmem t) (mul_left_cancel₀ hr.ne' hre)
  have hc : RoundPants.step s = RoundPants.step t := by
    have hk : Real.pi - 2 * BallArc.halfAngle ≠ 0 := by
      have : BallArc.halfAngle < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by norm_num)
      linarith
    exact mul_left_cancel₀ hk (by unfold capAngle at ha; linarith)
  by_cases hhalf : RoundPants.step t = 1 / 2
  · have hmid : ∀ x, RoundPants.step x = 1 / 2 → 5 / 2 * (x - 3 / 10) ∈ Icc (0 : ℝ) 1 :=
      fun x hx ↦ by
        by_contra hn
        rw [mem_Icc, not_and_or, not_le, not_le] at hn
        rcases hn with hn | hn
        · rw [RoundPants.step_of_le (by linarith)] at hx; norm_num at hx
        · rw [RoundPants.step_of_ge (by linarith)] at hx; norm_num at hx
    have := smoothTransition_strictMonoOn.injOn (hmid s (hc.trans hhalf)) (hmid t hhalf) hc
    linarith
  · have : (s - t) * (1 - 2 * RoundPants.step t) = 0 := by
      unfold RoundPants.bend at hb
      rw [hc] at hb
      linear_combination hb
    rcases mul_eq_zero.1 this with e | e
    · linarith
    · exact absurd (by linarith) hhalf

theorem deriv_ballCurve_ne_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv ballCurve t ≠ 0 := by
  have hs := RoundPants.hasDerivAt_step t
  set d := deriv RoundPants.step t
  have hb : HasDerivAt RoundPants.bend (1 + ((-2) * RoundPants.step t + (1 - 2 * t) * d)) t := by
    refine ((hasDerivAt_id' t).add ((((hasDerivAt_id' t).const_mul 2).const_sub 1).mul
      hs)).congr_deriv ?_
    ring
  have ha : HasDerivAt capAngle (-((Real.pi - 2 * BallArc.halfAngle) * d)) t :=
    (hs.const_mul _).const_sub _
  have h := (hb.const_sub 1).ofReal_comp.mul ((ha.ofReal_comp.mul_const I).cexp)
  intro e
  have e' := h.deriv.symm.trans e
  rw [mul_left_comm ((1 - RoundPants.bend t : ℝ) : ℂ), mul_comm (Complex.ofReal (-_)),
    ← mul_add] at e'
  have e0 := (mul_eq_zero.1 e').resolve_left (Complex.exp_ne_zero _)
  have hre := congrArg Complex.re e0
  have him := congrArg Complex.im e0
  simp at hre him
  have hr : (0 : ℝ) < 1 - RoundPants.bend t := by linarith [(RoundPants.bend_mem ht).2]
  have hd : d = 0 := by
    have hk : BallArc.halfAngle < Real.pi / 2 := Real.arcsin_lt_pi_div_two.2 (by norm_num)
    rcases him with h | h | h <;> linarith
  have hhalf : RoundPants.step t = 1 / 2 := by rw [hd] at hre; linarith
  have hlo : 3 / 10 < t := by
    by_contra hn
    rw [RoundPants.step_of_le (not_lt.1 hn)] at hhalf; norm_num at hhalf
  have hhi : t < 7 / 10 := by
    by_contra hn
    rw [RoundPants.step_of_ge (not_lt.1 hn)] at hhalf; norm_num at hhalf
  have hpos := deriv_smoothTransition_pos (x := 5 / 2 * (t - 3 / 10)) (by linarith) (by linarith)
  have hd' := (Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero
    (5 / 2 * (t - 3 / 10))).hasDerivAt.comp t
      (((hasDerivAt_id' t).sub_const (3 / 10)).const_mul (5 / 2))
  have := hs.unique hd'
  rw [hd] at this
  linarith

/-! ### The ball -/

/-- The ball with this arc, framed in the plane. -/
theorem exists_isUnitBall_ballCurve (r : ℕ) [r.AtLeastTwo] :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0))
      (ι : X.Carrier → E3) (i : Fin X.graph.numEdges),
      X.IsUnitBall ∧ X.IsPlanarIn (closedBall 0 1) ι ∧
      (∀ y, ι (X.bordism.outFace y) = Subtype.val y) ∧
      (∀ p, ι (X.bordism.outCollar p) = Canon.Manifold.RadialCollar.halfCollar 0 (-1) 1 p) ∧
      (∀ e : X.graph.Strand, e = Sum.inr i) ∧ X.graph.edgeColour i = BallArc.colour r ∧
      ι '' X.graph.image = slicePoint '' (ballCurve '' Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ι (X.graph.curve (Sum.inr i) t) = slicePoint (ballCurve t) ∧
        differential (collarModel 2) (𝓡 3) ι (X.graph.curve (Sum.inr i) t)
          (X.graph.velocity (Sum.inr i) t) = slicePoint (deriv ballCurve t) := by
  have hdγ : ∀ t, deriv (fun t ↦ slicePoint (ballCurve t)) t = slicePoint (deriv ballCurve t) :=
    fun t ↦ (slicePoint.hasFDerivAt.comp_hasDerivAt t
      (contDiff_ballCurve.differentiable (by simp) t).hasDerivAt).deriv
  obtain ⟨X, ι, i, hX, hpl, hout, hcol, hedge, hcolour, himg, hcur⟩ :=
    BallArc.exists_isUnitBall_of_planarArc r (γ := fun t ↦ slicePoint (ballCurve t))
      (slicePoint.contDiff.comp contDiff_ballCurve)
      (fun t ht e ↦ deriv_ballCurve_ne_zero t ht
        (slicePoint_injective ((hdγ t).symm.trans (e.trans slicePoint.map_zero.symm))))
      (fun s hs t ht h ↦ injOn_ballCurve hs ht (slicePoint_injective h))
      (fun t _ ↦ slicePoint_one _) (fun t _ ↦ by rw [hdγ, slicePoint_one])
      (fun t ht ↦ (slicePoint_two _).symm ▸ im_ballCurve_pos ht)
      (fun t ht ↦ by
        rw [norm_slicePoint, norm_ballCurve (Ioo_subset_Icc_self ht)]
        linarith [RoundPants.bend_pos ht.1 ht.2])
      slicePoint_ballCurve_zero slicePoint_ballCurve_one
      (by rw [hdγ, deriv_ballCurve_zero, map_neg]) (by rw [hdγ, deriv_ballCurve_one])
      (w := fun _ ↦ 1) contDiff_const fun _ _ ↦ one_pos
  exact ⟨X, ι, i, hX, hpl, hout, hcol, hedge, hcolour, himg.trans (image_image _ _ _).symm,
    fun t ht ↦ ⟨(hcur t ht).1, (hcur t ht).2.1.trans (hdγ t)⟩⟩

end Canon.PantsShell

end
