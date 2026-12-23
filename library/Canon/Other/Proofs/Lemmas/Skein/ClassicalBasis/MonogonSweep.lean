import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.LoopSweep
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.MonogonFamily

/-!
# A monogon is moved off a diagram

An arc bounding a disc without marked points is turned and shrunk inside its disc until it lies in
a small sector at its marked point that no strand of a given diagram enters. So it is isotopic to
an arc that still bounds such a disc, meets the diagram only at the marked point and has no
direction in common with it there.
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff Real

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

lemma hasDerivAt_sweepParam (t : ℝ) : HasDerivAt sweepParam π t :=
  (show HasDerivAt (fun y : ℝ => π * (y - 1 / 2)) (π * 1) t from
    ((hasDerivAt_id' t).sub_const (1 / 2)).const_mul π).congr_deriv (mul_one π)

lemma hasDerivAt_sweepRadius (r t : ℝ) :
    HasDerivAt (sweepRadius r) (r * (2 * (-Real.sin (sweepParam t) * π))) t :=
  (((Real.hasDerivAt_cos _).comp t (hasDerivAt_sweepParam t)).const_mul 2).const_mul r

/-- The map of the disc that takes the round circle to the swept one. -/
def sweepTurn (r ψ l : ℝ) (v : ℂ) : ℂ := argPoint (r * ‖v‖) (ψ + l * v.arg)

lemma sweepTurn_id : sweepTurn 1 0 1 = id := funext fun v => by
  simp [sweepTurn, argPoint_norm_arg]

lemma norm_le_two_cos_arg {v : ℂ} (hv : v ∈ closedBall (1 : ℂ) 1) :
    0 ≤ v.re ∧ ‖v‖ * ‖v‖ ≤ ‖v‖ * (2 * Real.cos v.arg) ∧ (v ≠ 0 → 0 < v.re) := by
  rw [mem_closedBall, dist_eq_norm, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply] at hv
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hv
  have hn : ‖v‖ * ‖v‖ = v.re * v.re + v.im * v.im := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, sq]
  refine ⟨by nlinarith, ?_, fun h => ?_⟩
  · have hre : v.re = ‖v‖ * Real.cos v.arg := (Complex.norm_mul_cos_arg v).symm
    linarith
  · have := mul_pos (norm_pos_iff.2 h) (norm_pos_iff.2 h)
    nlinarith

/-- The parameter of an angle of the round circle. -/
def sweepTime (θ : ℝ) : ℝ := θ / π + 1 / 2

lemma sweepParam_sweepTime (θ : ℝ) : sweepParam (sweepTime θ) = θ := by
  rw [sweepParam, sweepTime, add_sub_cancel_right, mul_div_cancel₀ _ Real.pi_ne_zero]

lemma sweepTime_mem {θ : ℝ} (h : θ ∈ Icc (-(π / 2)) (π / 2)) : sweepTime θ ∈ Icc (0 : ℝ) 1 := by
  rw [sweepTime, div_add_div _ _ Real.pi_ne_zero two_ne_zero]
  exact ⟨div_nonneg (by linarith [h.1]) (by positivity),
    (div_le_one (by positivity)).2 (by linarith [h.2])⟩

lemma sweepTime_mem_Ioo {θ : ℝ} (h : θ ∈ Ioo (-(π / 2)) (π / 2)) :
    sweepTime θ ∈ Ioo (0 : ℝ) 1 := by
  rw [sweepTime, div_add_div _ _ Real.pi_ne_zero two_ne_zero]
  exact ⟨div_pos (by linarith [h.1]) (by positivity),
    (div_lt_one (by positivity)).2 (by linarith [h.2])⟩

namespace IsSweep

variable {r ψ l : ℝ} (h : IsSweep r ψ l)
include h

lemma sweepTurn_mem {v : ℂ} (hv : v ∈ closedBall (1 : ℂ) 1) :
    sweepTurn r ψ l v ∈ closedBall (1 : ℂ) 1 := by
  rcases eq_or_ne v 0 with rfl | hne
  · simp [sweepTurn]
  have hI := arg_mem_of_re_nonneg (norm_le_two_cos_arg hv).1
  have hn := le_of_mul_le_mul_left (norm_le_two_cos_arg hv).2.1 (norm_pos_iff.2 hne)
  have hle := h.radius_le (sweepTime_mem hI)
  rw [sweepRadius, sweepAngle, sweepParam_sweepTime] at hle
  exact mem_closedBall_one_of_le (mul_nonneg h.1.le (norm_nonneg v))
    ((mul_le_mul_of_nonneg_left hn h.1.le).trans hle)

lemma sweepTurn_ne_zero {v : ℂ} (hv : v ≠ 0) : sweepTurn r ψ l v ≠ 0 :=
  norm_ne_zero_iff.1 (by
    rw [sweepTurn, norm_argPoint]
    exact (abs_pos.2 (mul_pos h.1 (norm_pos_iff.2 hv)).ne').ne')

lemma abs_turned_lt {v : ℂ} (hv : v ∈ closedBall (1 : ℂ) 1) (hne : v ≠ 0) :
    |ψ + l * v.arg| < π / 2 := by
  have harg := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2
      (.inl ((norm_le_two_cos_arg hv).2.2 hne)))
  have := h.abs_angle_lt (sweepTime_mem_Ioo harg)
  rwa [sweepAngle, sweepParam_sweepTime] at this

lemma injOn_sweepTurn : InjOn (sweepTurn r ψ l) (closedBall (1 : ℂ) 1) := by
  intro v hv w hw e
  rcases eq_or_ne v 0 with rfl | hv0
  · by_contra hne
    exact h.sweepTurn_ne_zero (Ne.symm hne) (e.symm.trans (by simp [sweepTurn]))
  rcases eq_or_ne w 0 with rfl | hw0
  · exact absurd (e.trans (by simp [sweepTurn])) (h.sweepTurn_ne_zero hv0)
  obtain ⟨hn, k, hk⟩ := (argPoint_eq_iff (mul_pos h.1 (norm_pos_iff.2 hv0))
    (mul_nonneg h.1.le (norm_nonneg w))).1 e
  have h1 := abs_lt.1 (h.abs_turned_lt hv hv0)
  have h2 := abs_lt.1 (h.abs_turned_lt hw hw0)
  have k1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [Real.pi_pos]
  have k2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [Real.pi_pos]
  norm_cast at k1 k2
  obtain rfl : k = 0 := by omega
  simp only [Int.cast_zero, zero_mul, add_zero, add_right_inj] at hk
  rw [← argPoint_norm_arg v, ← argPoint_norm_arg w, mul_left_cancel₀ h.1.ne' hn,
    mul_left_cancel₀ h.pos.ne' hk]

lemma continuousOn_sweepTurn : ContinuousOn (sweepTurn r ψ l) (closedBall (1 : ℂ) 1) := by
  intro v hv
  rcases eq_or_ne v 0 with rfl | hne
  · rw [ContinuousWithinAt, show sweepTurn r ψ l 0 = 0 by simp [sweepTurn]]
    refine squeeze_zero_norm (a := fun w : ℂ => r * ‖w‖) (fun w => ?_) ?_
    · rw [sweepTurn, norm_argPoint, abs_of_nonneg (mul_nonneg h.1.le (norm_nonneg w))]
    · exact ((continuous_const.mul continuous_norm).tendsto' (0 : ℂ) 0 (by simp)).mono_left
        nhdsWithin_le_nhds
  · exact (contDiff_argPoint.continuous.continuousAt.comp
      ((continuous_const.mul continuous_norm).continuousAt.prodMk
        (continuousAt_const.add (continuousAt_const.mul
          (Complex.continuousAt_arg (.inl ((norm_le_two_cos_arg hv).2.2
              hne))))))).continuousWithinAt

omit h in
/-- The round circle is turned to the swept one. -/
lemma image_sweepTurn_sphere :
    sweepTurn r ψ l '' sphere (1 : ℂ) 1 = sweepPoint r ψ l '' Icc 0 1 := by
  have hball : ∀ θ : ℝ, argPoint (2 * Real.cos θ) θ ∈ sphere (1 : ℂ) 1 := fun θ => by
    rw [mem_sphere, dist_eq_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [argPoint, Circle.coe_exp, Complex.sub_re, Complex.sub_im, Complex.smul_re,
      Complex.smul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.one_re,
      Complex.one_im, smul_eq_mul, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rcases eq_or_ne v 0 with rfl | hne
    · exact ⟨0, by simp, by
        rw [show (0 : ℝ) = endParam false from rfl, sweepPoint, sweepRadius_endParam]
        simp [sweepTurn]⟩
    have hv' := sphere_subset_closedBall hv
    refine ⟨sweepTime v.arg, sweepTime_mem (arg_mem_of_re_nonneg (norm_le_two_cos_arg hv').1), ?_⟩
    have hn : ‖v‖ = 2 * Real.cos v.arg := by
      refine mul_left_cancel₀ (norm_ne_zero_iff.2 hne) ?_
      rw [mem_sphere, dist_eq_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hv
      simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero] at hv
      have hre : v.re = ‖v‖ * Real.cos v.arg := (Complex.norm_mul_cos_arg v).symm
      rw [← sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      linarith
    rw [sweepPoint, sweepRadius, sweepAngle, sweepParam_sweepTime, sweepTurn, hn]
  · rintro _ ⟨t, ht, rfl⟩
    have hI := abs_le.1 (sweepParam_mem ht)
    refine ⟨argPoint (2 * Real.cos (sweepParam t)) (sweepParam t), hball _, ?_⟩
    rcases (Real.cos_nonneg_of_mem_Icc hI).eq_or_lt with h0 | h0
    · simp [sweepPoint, sweepRadius, sweepTurn, ← h0]
    · rw [sweepTurn, norm_argPoint, abs_of_pos (mul_pos two_pos h0),
        arg_argPoint (mul_pos two_pos h0)
          ⟨by linarith [hI.1, Real.pi_pos], by linarith [hI.2, Real.pi_pos]⟩]
      rfl

end IsSweep

lemma argPoint_eq_smul (r θ : ℝ) : argPoint r θ = r • argPoint 1 θ := by
  simp [argPoint]

/-- Two positive multiples of a vector and a direction determine the vector. -/
lemma eq_argPoint_of_smul {v : ℂ} {c d θ : ℝ} (hc : 0 < c) (hd : 0 < d)
    (h : argPoint c θ = d • v) : argPoint ‖v‖ θ = v := by
  have hn := congrArg norm h
  rw [norm_argPoint, abs_of_pos hc, norm_smul, Real.norm_of_nonneg hd.le] at hn
  apply smul_right_injective ℂ hd.ne'
  show d • argPoint ‖v‖ θ = d • v
  rw [← h, argPoint, argPoint, smul_smul, hn]

namespace MonogonChart

variable {f : closedBall (0 : ℂ) 1 → S.carrier} {m : S.carrier} (M : MonogonChart f m)

/-- The direction in the centred chart of a swept arc at an end. -/
def endAngle (ψ l : ℝ) (β : Bool) : ℝ := (M.polarData (0, sweepAngle ψ l (endParam β))).2

lemma endData {r ψ l : ℝ} (h : IsSweep r ψ l) (β : Bool) :
    (sweepRadius r (endParam β), sweepAngle ψ l (endParam β)) ∈ M.flatDomain ∧
      endParam β ∈ Icc (0 : ℝ) 1 := by
  have ht : endParam β ∈ Icc (0 : ℝ) 1 := by cases β <;> simp [endParam]
  exact ⟨M.mem_flatDomain h ht (by rw [sweepRadius_endParam]; exact M.param.flatRadius_pos), ht⟩

lemma contMDiffOn_arc_time {r ψ l : ℝ} (h : IsSweep r ψ l) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (M.arc r ψ l) (Icc 0 1) :=
  ContMDiffOn.comp (g := fun p : ℝ × ℝ => M.arc r ψ l p.2) (f := fun t : ℝ => ((0 : ℝ), t))
    (M.contMDiffOn_arc (r := fun _ => r) (ψ := fun _ => ψ) (l := fun _ => l) contDiff_const
      contDiff_const contDiff_const fun _ => h)
    ((contMDiffOn_const (c := (0 : ℝ))).prodMk contMDiffOn_id) fun _ ht => ⟨trivial, ht⟩

/-- The velocity into a swept arc at an end. -/
lemma endVelocity_arc {r ψ l : ℝ} (h : IsSweep r ψ l) (β : Bool) :
    ∃ c > (0 : ℝ), Complex.orthonormalBasisOneI.repr.symm (endVelocity S (M.arc r ψ l) β) =
      argPoint c (M.endAngle ψ l β) := by
  set J := Complex.orthonormalBasisOneI.repr
  set κ := PlaneCoords.chart m (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2)))
  obtain ⟨hq₀, ht⟩ := M.endData h β
  set q : ℝ → ℝ × ℝ := fun t => (sweepRadius r t, sweepAngle ψ l t)
  have hparam : ContDiff ℝ ∞ sweepParam := contDiff_const.mul (contDiff_id.sub contDiff_const)
  have hqd : ContDiff ℝ ∞ q := (contDiff_const.mul (contDiff_const.mul
    (Real.contDiff_cos.comp hparam))).prodMk (contDiff_const.add (contDiff_const.mul hparam))
  set U := Icc (0 : ℝ) 1 ∩ {t | sweepRadius r t < M.param.flatRadius}
  have hmaps : MapsTo q U M.flatDomain := fun t ht => M.mem_flatDomain h ht.1 ht.2
  have htU : endParam β ∈ U := ⟨ht, by
    show sweepRadius r (endParam β) < _
    rw [sweepRadius_endParam]; exact M.param.flatRadius_pos⟩
  have hU : U ∈ 𝓝[Icc 0 1] (endParam β) := inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds ((isOpen_lt (continuous_fst.comp hqd.continuous)
      continuous_const).mem_nhds htU.2))
  -- the curve in the centred chart
  set W : ℝ → ℂ := fun t => argPoint ‖M.quotient (q t)‖ (M.polarData (q t)).2
  have hW : ContDiffOn ℝ ∞ W U := contDiff_argPoint.comp_contDiffOn
    (((M.contDiff_quotient.comp hqd).contDiffOn.norm ℝ fun t ht =>
      Complex.slitPlane_ne_zero (M.quotient_mem (hmaps ht)).2.1).prodMk
      (contDiff_snd.comp_contDiffOn (M.contDiffOn_polarData.comp hqd.contDiffOn hmaps)))
  have heq : ∀ t ∈ U, cornerCoord m (M.arc r ψ l t) = sweepRadius r t • W t := fun t ht => by
    obtain ⟨-, -, h1, h2⟩ := M.polarData_mem (hmaps ht)
    rw [arc, sweepPoint, M.round_eq (hmaps ht),
      M.isDiscSector.1.isChartRadius.cornerCoord_cornerInv h1 h2]
    simp only [W, argPoint, smul_smul]
    rfl
  have hd1 : HasDerivWithinAt (fun t => sweepRadius r t • W t)
      ((r * (2 * (-Real.sin (sweepParam (endParam β)) * π))) • W (endParam β)) U (endParam β) := by
    refine ((hasDerivAt_sweepRadius r (endParam β)).hasDerivWithinAt.smul
      (hW.differentiableOn (by simp) _ htU).hasDerivWithinAt).congr_deriv ?_
    rw [sweepRadius_endParam, zero_smul, zero_add]
  have hm : M.arc r ψ l (endParam β) = m := M.arc_endParam r ψ l β
  have hd2 : HasDerivWithinAt (fun t => cornerCoord m (M.arc r ψ l t))
      ((r * (2 * (-Real.sin (sweepParam (endParam β)) * π))) • W (endParam β)) (Icc 0 1)
        (endParam β) :=
    (hd1.congr heq (heq _ htU)).mono_of_mem_nhdsWithin hU
  have hκ := PlaneCoords.hasDerivWithinAt_comp (κ := κ) (a := true) (c := M.arc r ψ l)
    (by simpa [paramDomain] using M.contMDiffOn_arc_time h) (endParam_mem_paramDomain β)
    (hm.symm ▸ PlaneCoords.mem_chart_source m _)
  rw [hm, PlaneCoords.differential_chart] at hκ
  have hd3 := J.symm.toContinuousLinearEquiv.hasFDerivAt.comp_hasDerivWithinAt (endParam β) hκ
  have hv := (uniqueDiffOn_Icc zero_lt_one (endParam β) ht).eq_deriv _
    (show HasDerivWithinAt (fun t => cornerCoord m (M.arc r ψ l t)) _ (Icc 0 1) (endParam β) from
      hd3) hd2
  have hW0 : W (endParam β) = argPoint ‖M.quotient (q (endParam β))‖ (M.endAngle ψ l β) := by
    simp only [W, endAngle, q, sweepRadius_endParam]
  have hne : 0 < ‖M.quotient (q (endParam β))‖ :=
    norm_pos_iff.2 (Complex.slitPlane_ne_zero (M.quotient_mem (hmaps htU)).2.1)
  refine ⟨r * (2 * π) * ‖M.quotient (q (endParam β))‖,
    mul_pos (mul_pos h.1 Real.two_pi_pos) hne, ?_⟩
  have hv' : J.symm (curveVelocityWithin S true (M.arc r ψ l) (endParam β)) =
      (r * (2 * (-Real.sin (sweepParam (endParam β)) * π))) • W (endParam β) := hv
  rw [endVelocity, map_smul, hv', hW0, argPoint, argPoint, smul_smul, smul_smul,
    sweepParam_endParam]
  congr 1
  cases β <;> simp

lemma endAngle_mem {r ψ l : ℝ} (h : IsSweep r ψ l) (β : Bool) :
    M.endAngle ψ l β ∈ Icc (M.lower 0) (M.upper 0) := by
  have := (M.polarData_mem (M.endData h β).1).2.1
  simpa [endAngle, polarData, sweepRadius_endParam] using this

lemma endAngle_ne {r ψ l : ℝ} (h : IsSweep r ψ l) :
    M.endAngle ψ l false ≠ M.endAngle ψ l true := by
  intro e
  have hR := M.isDiscSector.1.isChartRadius.1
  have hd := sub_ne_zero.2 (M.isDiscSector.1.lt 0 ⟨le_rfl, hR.le⟩).ne'
  simp only [endAngle, polarData, zero_mul, quotient_zero, cornerAngle, add_right_inj] at e
  have harg := (div_left_inj' Real.pi_ne_zero).1 (add_right_cancel (mul_right_cancel₀ hd e))
  set L := fderiv ℝ M.param.flat 0
  set u : ℂ := (Circle.exp (sweepAngle ψ l (endParam false)) : ℂ)
  set w : ℂ := (Circle.exp (sweepAngle ψ l (endParam true)) : ℂ)
  have hne : ∀ z : Circle, L (z : ℂ) ≠ 0 := fun z he =>
    Circle.coe_ne_zero _ (M.param.injective_fderiv_flat (he.trans (map_zero _).symm))
  have h1 : L u = L ((‖L u‖ / ‖L w‖) • w) := by
    rw [map_smul]
    conv_lhs => rw [← argPoint_norm_arg (L u), harg]
    conv_rhs => arg 2; rw [← argPoint_norm_arg (L w)]
    rw [argPoint, argPoint, smul_smul, div_mul_cancel₀ _ (norm_ne_zero_iff.2 (hne _))]
  have h2 := M.param.injective_fderiv_flat h1
  have h3 : ‖L u‖ / ‖L w‖ = 1 := by
    have := congrArg norm h2
    rw [Circle.norm_coe, norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))] at this
    exact this.symm
  rw [h3, one_smul] at h2
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Subtype.ext h2)
  simp only [sweepAngle, sweepParam_endParam, Bool.cond_false, Bool.cond_true] at hk
  have k1 : (k : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; nlinarith [h.pos, Real.pi_pos]
  have k2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [h.2.2.1, Real.pi_pos]
  norm_cast at k1 k2
  omega

/-- A swept arc is a transverse multicurve. -/
lemma isTransverse_arc {r ψ l : ℝ} (h : IsSweep r ψ l) :
    IsTransverseMulticurve S (fun _ : Fin 1 => true) fun _ => M.arc r ψ l := by
  have hsub := fun (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) => Ioo_subset_Icc_self ht
  refine ⟨fun i hi => absurd hi (by simp), fun i => by
    simpa [paramDomain] using M.contMDiffOn_arc_time h, fun i t ht => ?_, fun i _ β => ⟨?_, ?_⟩,
    fun i t ht => M.arc_mem_freePoints h (by simpa [innerDomain] using ht), ?_, ?_, ?_⟩
  · rcases mem_innerDomain_or_eq_endParam (c := true) ht with ht' | ⟨-, β, rfl⟩
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := by simpa [innerDomain] using ht'
      have hI : Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht'.1 ht'.2
      have hparam := hasDerivAt_sweepParam t
      set ρ := sweepRadius r t
      set φ := sweepAngle ψ l t
      have hdφ : HasDerivAt (fun t => sweepAngle ψ l t) (l * π) t :=
        (hparam.const_mul l).const_add ψ
      have hexp : HasDerivAt (fun t => (Circle.exp (sweepAngle ψ l t) : ℂ))
          ((Circle.exp φ : ℂ) * ((l * π : ℝ) * Complex.I)) t := by
        simp only [Circle.coe_exp]
        exact ((hdφ.ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by simp [φ])
      have hz : HasDerivAt (sweepPoint r ψ l) _ t := (hasDerivAt_sweepRadius r t).smul hexp
      have hd := hz.hasFDerivAt.hasMFDerivAt
      have hp := (M.param.contMDiffAt _ (M.param.subset_dom
        ⟨h.mem_closedBall (hsub t ht'), h.ne_zero ht'⟩))
      rw [curveVelocityWithin, show paramDomain true = Icc (0 : ℝ) 1 from rfl,
        mfderivWithin_of_mem_nhds hI, show M.arc r ψ l = M.round ∘ sweepPoint r ψ l from rfl,
        mfderiv_comp t (hp.mdifferentiableAt (by simp)) hd.mdifferentiableAt]
      intro h0
      have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (sweepPoint r ψ l) t (1 : ℝ) = 0 :=
        M.param.injective_mfderiv _ (M.param.subset_dom
          ⟨h.mem_closedBall (hsub t ht'), h.ne_zero ht'⟩) (h0.trans (map_zero _).symm)
      rw [mfderiv_eq_fderiv] at h1
      have h2 : deriv (sweepPoint r ψ l) t = 0 := fderiv_apply_one_eq_deriv.symm.trans h1
      rw [hz.deriv] at h2
      have hu : (Circle.exp φ : ℂ) ≠ 0 := Circle.coe_ne_zero _
      have h3 : (ρ : ℂ) * ((l * π : ℝ) * Complex.I) +
          ((r * (2 * (-Real.sin (sweepParam t) * π)) : ℝ) : ℂ) = 0 := by
        apply mul_left_cancel₀ hu
        rw [mul_zero, ← h2, Complex.real_smul, Complex.real_smul]
        ring
      have h4 := congrArg Complex.im h3
      simp [ρ, h.pos.ne', (h.radius_pos ht').ne', Real.pi_ne_zero] at h4
    · obtain ⟨c, hc, he⟩ := M.endVelocity_arc h β
      intro h0
      rw [endVelocity, h0, smul_zero, map_zero] at he
      exact hc.ne' (by simpa using congrArg norm he.symm)
  · show M.arc r ψ l (endParam β) ∈ S.marked
    rw [M.arc_endParam]; exact M.mem_marked
  · intro hb
    change (𝓡∂ 2).IsBoundaryPoint (M.arc r ψ l (endParam β)) at hb
    rw [M.arc_endParam, ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at hb
    have hR := M.isDiscSector.1.isChartRadius
    have hm : cornerHeight m = 0 := by
      by_contra hne
      have := hR.isInteriorPoint_cornerInv (z := 0) (by simpa using hR.1.le)
        (by simpa using (cornerHeight_nonneg m).lt_of_ne (Ne.symm hne))
      rw [cornerInv_zero] at this
      exact hb this
    obtain ⟨c, hc, he⟩ := M.endVelocity_arc h β
    intro h0
    have h1 : (0 : ℝ) = c * Real.cos (M.endAngle ψ l β) := by
      rw [← re_argPoint, ← he, ← repr_apply_zero, LinearIsometryEquiv.apply_symm_apply]
      exact h0.symm
    obtain ⟨h2, h3⟩ := M.isDiscSector.1.mem_Ioo hm 0 ⟨le_rfl, hR.1.le⟩
    have hm' := M.endAngle_mem h β
    exact (mul_pos hc (Real.cos_pos_of_mem_Ioo ⟨h2.trans_le hm'.1, hm'.2.trans_lt h3⟩)).ne h1
  · intro i j s hs t ht e hne
    refine absurd ⟨Subsingleton.elim i j, 0, ?_⟩ hne
    rw [M.arc_injOn h (by simpa [innerDomain] using hs) (by simpa [innerDomain] using ht) e]
    simp
  · intro i j k a ha b hb _ _ e _
    refine .inl ⟨Subsingleton.elim i j, 0, ?_⟩
    rw [M.arc_injOn h (by simpa [innerDomain] using ha) (by simpa [innerDomain] using hb) e]
    simp
  · intro i j _ _ α β _ hne c hc
    have hab : α ≠ β := fun e => hne ⟨Subsingleton.elim i j, e⟩
    obtain ⟨ca, hca, hea⟩ := M.endVelocity_arc h α
    obtain ⟨cb, hcb, heb⟩ := M.endVelocity_arc h β
    intro e
    have e' : argPoint ca (M.endAngle ψ l α) = argPoint (c * cb) (M.endAngle ψ l β) := by
      rw [← hea, e, map_smul, heb, argPoint, argPoint, smul_smul]
    obtain ⟨-, k, hk⟩ := (argPoint_eq_iff hca (mul_pos hc hcb).le).1 e'
    have hwid := M.isDiscSector.1.lt_add 0 ⟨le_rfl, M.isDiscSector.1.isChartRadius.1.le⟩
    have ma := M.endAngle_mem h α
    have mb := M.endAngle_mem h β
    have k1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by
      push_cast; nlinarith [ma.1, mb.2, Real.pi_pos]
    have k2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [ma.2, mb.1, Real.pi_pos]
    norm_cast at k1 k2
    obtain rfl : k = 0 := by omega
    simp only [Int.cast_zero, zero_mul, add_zero] at hk
    cases α <;> cases β
    exacts [hab rfl, M.endAngle_ne h hk.symm, M.endAngle_ne h hk, hab rfl]

/-- The diagram of a swept arc. -/
def arcDiagram {r ψ l : ℝ} (h : IsSweep r ψ l) : CurveDiagram S :=
  ⟨1, fun _ => true, fun _ => M.arc r ψ l, M.isTransverse_arc h⟩

lemma image_arc {r ψ l : ℝ} (h : IsSweep r ψ l) :
    M.arc r ψ l '' Icc 0 1 = M.round '' (sweepTurn r ψ l '' sphere (1 : ℂ) 1) := by
  rw [IsSweep.image_sweepTurn_sphere, ← image_comp]
  rfl

lemma boundsDisc_arcDiagram {r ψ l : ℝ} (h : IsSweep r ψ l) (i : Fin (M.arcDiagram h).numCurves) :
    (M.arcDiagram h).BoundsDisc i 0 := by
  have hmem : ∀ z : closedBall (0 : ℂ) 1, 1 + (z : ℂ) ∈ closedBall (1 : ℂ) 1 := fun z => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact mem_closedBall_zero_iff.1 z.2
  set g : closedBall (0 : ℂ) 1 → S.carrier := fun z => M.round (sweepTurn r ψ l (1 + z))
  have hg : Continuous g :=
    (M.param.continuousOn.comp h.continuousOn_sweepTurn fun v hv =>
        h.sweepTurn_mem hv).comp_continuous
      (continuous_const.add continuous_subtype_val) hmem
  have hinj : Injective g := fun a b e => Subtype.ext (add_left_cancel (h.injOn_sweepTurn (hmem a)
    (hmem b) (M.param.injOn (h.sweepTurn_mem (hmem a)) (h.sweepTurn_mem (hmem b)) e)))
  refine ⟨g, (hg.isClosedEmbedding hinj).isEmbedding, ?_, ?_⟩
  · rw [CurveDiagram.component, show paramDomain ((M.arcDiagram h).isArc i) = Icc 0 1 from rfl,
      show (M.arcDiagram h).curve i = M.arc r ψ l from rfl, M.image_arc h]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨_, ⟨1 + (z : ℂ), by simpa [mem_sphere, dist_eq_norm] using hz, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨⟨v - 1, by simpa [mem_closedBall, dist_eq_norm] using le_of_eq (mem_sphere.1 hv)⟩,
        by simpa [mem_sphere, dist_eq_norm] using hv, ?_⟩
      simp [g]
  · rw [ncard_eq_zero (S.marked.finite_toSet.subset inter_subset_right)]
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨z, hz, rfl⟩, hmk⟩
    have hne : 1 + (z : ℂ) ≠ 0 := fun e => by
      have : (z : ℂ) = -1 := eq_neg_of_add_eq_zero_right e
      simp [this] at hz
    have hball := h.sweepTurn_mem (hmem z)
    exact (M.subset_freePoints ⟨M.param.image_closedBall.subset (mem_image_of_mem _ hball), fun e =>
      h.sweepTurn_ne_zero hne (M.param.injOn hball (by simp)
        (e.trans M.param.map_zero.symm))⟩).2 hmk

end MonogonChart

namespace CurveDiagram

variable {m : S.carrier}

/-- In a direction which no strand at `m` has, a curve does not come near `m`. -/
lemma eventually_notMem_component (A : CurveDiagram S) (j : Fin A.numCurves) (hm : m ∈ S.marked)
    {θ₀ : ℝ} (hfree : ∀ β, A.isArc j = true → A.curve j (endParam β) = m →
      argPoint ‖Complex.orthonormalBasisOneI.repr.symm (endVelocity S (A.curve j) β)‖ θ₀ ≠
        Complex.orthonormalBasisOneI.repr.symm (endVelocity S (A.curve j) β)) :
    ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, 0 ≤ (argPoint q.1 q.2).re + cornerHeight m →
      cornerInv m (argPoint q.1 q.2) ∉ A.component j := by
  obtain ⟨R₀, hR₀⟩ := exists_isChartRadius m
  set J := Complex.orthonormalBasisOneI.repr
  have hpos : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, 0 < q.1 :=
    tendsto_fst.eventually self_mem_nhdsWithin
  have hsmall : ∀ {R : ℝ}, 0 < R → ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, ‖argPoint q.1 q.2‖ ≤ R :=
    fun {R} hR => by
      filter_upwards [hpos, tendsto_fst.eventually ((eventually_le_nhds hR).filter_mono
        nhdsWithin_le_nhds)] with q h1 h2
      rwa [norm_argPoint, abs_of_pos h1]
  have hoff : ∀ {K : Set S.carrier}, IsCompact K → m ∉ K →
      ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, 0 ≤ (argPoint q.1 q.2).re + cornerHeight m →
        cornerInv m (argPoint q.1 q.2) ∉ K := fun {K} hK hmK => by
    obtain ⟨R, hR, hd⟩ :=
      ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
        (hR₀.eventually_disjoint hK hmK)).exists
    filter_upwards [hsmall hR] with q hq hre
    exact Set.disjoint_left.1 hd ⟨_, ⟨hq, hre⟩, rfl⟩
  cases hj : A.isArc j
  · refine hoff (A.isCompact_component j) ?_
    rintro ⟨t, -, rfl⟩
    exact A.isTransverse.notMem_marked (by rw [hj]; trivial) hm
  have hpd : paramDomain (A.isArc j) = Icc 0 1 := by simp [hj, paramDomain]
  have hc := A.isTransverse.continuousOn j
  set o : Bool → ℝ → ℝ := fun β u => bif β then 1 - u else u
  have hoI : ∀ β, ∀ u ∈ Icc (0 : ℝ) (1 / 2), o β u ∈ paramDomain (A.isArc j) := fun β u hu => by
    rw [hpd]
    cases β <;> simp only [o, Bool.cond_true, Bool.cond_false] <;> constructor <;>
      linarith [hu.1, hu.2]
  have hhalf : ∀ β, ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀,
      0 ≤ (argPoint q.1 q.2).re + cornerHeight m →
      cornerInv m (argPoint q.1 q.2) ∉ (fun u => A.curve j (o β u)) '' Icc 0 (1 / 2) := by
    intro β
    have hcu : ContinuousOn (fun u => A.curve j (o β u)) (Icc 0 (1 / 2)) := by
      refine hc.comp ?_ (hoI β)
      cases β <;> simp only [o, Bool.cond_true, Bool.cond_false] <;> fun_prop
    have hat : ∀ u ∈ Icc (0 : ℝ) (1 / 2), A.curve j (o β u) = m → u = 0 := fun u hu he => by
      obtain ⟨-, β', hb⟩ := (A.isTransverse.mem_marked_iff (hoI β u hu)).1 (he ▸ hm)
      cases β <;> cases β' <;> simp [o, endParam] at hb <;> linarith [hu.1, hu.2]
    have ho0 : o β 0 = endParam β := by cases β <;> simp [o, endParam]
    by_cases hend : A.curve j (endParam β) = m
    swap
    · refine hoff (isCompact_Icc.image_of_continuousOn hcu) ?_
      rintro ⟨u, hu, he⟩
      obtain rfl := hat u hu he
      exact hend (by simpa only [ho0] using he)
    obtain ⟨l₀, hl₀, hg⟩ := exists_end_graph hj β hend
    obtain ⟨ρ, hρ, a, hl2, ha, -, -, hall, -, hv⟩ := hg (l₀ / 2) ⟨half_pos hl₀, half_lt_self hl₀⟩
    have hK : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, 0 ≤ (argPoint q.1 q.2).re + cornerHeight m →
        cornerInv m (argPoint q.1 q.2) ∉
          (fun u => A.curve j (o β u)) '' Icc (l₀ / 2) (1 / 2) := by
      refine hoff (isCompact_Icc.image_of_continuousOn
        (hcu.mono (Icc_subset_Icc_left (half_pos hl₀).le))) ?_
      rintro ⟨u, hu, he⟩
      linarith [hu.1, hat u (Icc_subset_Icc_left (half_pos hl₀).le hu) he]
    have hne : argPoint 1 θ₀ ≠ argPoint 1 (a 0) := fun e => hfree β hj hend (by
      rw [argPoint_eq_smul, e, ← argPoint_eq_smul]; exact hv)
    have hsep : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, argPoint 1 q.2 ≠ argPoint 1 (a q.1) := by
      have hp : Continuous fun θ => argPoint 1 θ :=
        contDiff_argPoint.continuous.comp (Continuous.prodMk_right 1)
      have h1 : Tendsto (fun q : ℝ × ℝ => (argPoint 1 q.2, argPoint 1 (a q.1)))
          ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀) (𝓝 (argPoint 1 θ₀, argPoint 1 (a 0))) :=
        ((hp.tendsto θ₀).comp tendsto_snd).prodMk_nhds ((hp.tendsto (a 0)).comp
          (((ha.continuousOn 0 (left_mem_Icc.2 hρ.le)).tendsto.mono_left
            (nhdsWithin_le_of_mem (Icc_mem_nhdsGT hρ))).comp tendsto_fst))
      exact h1.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds hne)
    filter_upwards [hK, hsep, hpos, hsmall hR₀.1] with q h1 h2 h3 h4 hre
    rintro ⟨u, hu, he⟩
    rcases le_or_gt u (l₀ / 2) with hul | hul
    · obtain ⟨-, hcu', -⟩ := hall u ⟨hu.1, hul⟩
      have he' : A.curve j (bif β then 1 - u else u) = cornerInv m (argPoint q.1 q.2) := he
      rw [he', hR₀.cornerCoord_cornerInv h4 hre, norm_argPoint, abs_of_pos h3,
        argPoint_eq_smul q.1 q.2, argPoint_eq_smul q.1 (a q.1)] at hcu'
      exact h2 (smul_right_injective ℂ h3.ne' hcu')
    · exact h1 hre ⟨u, ⟨hul.le, hu.2⟩, he⟩
  filter_upwards [hhalf false, hhalf true] with q h0 h1 hre
  rintro ⟨t, ht, he⟩
  rw [hpd] at ht
  rcases le_or_gt t (1 / 2) with h | h
  · exact h0 hre ⟨t, ⟨ht.1, h⟩, by simpa [o] using he⟩
  · exact h1 hre ⟨1 - t, ⟨by linarith [ht.2], by linarith⟩, by simpa [o] using he⟩

/-- A monogon can be turned and shrunk so far that none of its points but the corner lies on a given
diagram and no direction at the corner is one of its. -/
lemma _root_.Canon.MarkedSurface.MonogonChart.exists_free_sweep
    {f : closedBall (0 : ℂ) 1 → S.carrier} (M : MonogonChart f m) (A : CurveDiagram S) :
    ∃ (ε ψ₁ l₁ : ℝ) (_ : IsSweep ε ψ₁ l₁),
      (∀ t ∈ Ioo (0 : ℝ) 1, M.arc ε ψ₁ l₁ t ∉ A.image) ∧
      ∀ β k β', A.isArc k = true → A.curve k (endParam β') = m →
        argPoint ‖Complex.orthonormalBasisOneI.repr.symm (endVelocity S (A.curve k) β')‖
            (M.endAngle ψ₁ l₁ β) ≠
          Complex.orthonormalBasisOneI.repr.symm (endVelocity S (A.curve k) β') := by
  set J := Complex.orthonormalBasisOneI.repr
  have hR := M.isDiscSector.1.isChartRadius
  have h00 : (0 : ℝ) ∈ Icc 0 M.radius := ⟨le_rfl, hR.1.le⟩
  have hlt := M.isDiscSector.1.lt 0 h00
  have hwid := M.isDiscSector.1.lt_add 0 h00
  set v : Fin A.numCurves × Bool → ℂ := fun e => J.symm (endVelocity S (A.curve e.1) e.2)
  set E : Set (Fin A.numCurves × Bool) :=
    {e | A.isArc e.1 = true ∧ A.curve e.1 (endParam e.2) = m}
  have hv : ∀ e ∈ E, v e ≠ 0 := fun e he h => by
    have h' := J.symm.injective (h.trans (map_zero _).symm)
    rw [endVelocity, smul_eq_zero] at h'
    refine A.isTransverse.2.2.1 e.1 (endParam e.2) (he.1 ▸ endParam_mem_paramDomain e.2) ?_
    rw [he.1]
    exact h'.resolve_left (by cases e.2 <;> simp)
  -- a direction in the sector without strands of `A`
  obtain ⟨θ₀, hθ₀, hfree⟩ : ∃ θ ∈ Ioo (M.lower 0) (M.upper 0),
      θ ∉ ⋃ e ∈ E, {θ | θ ∈ Ioo (M.lower 0) (M.upper 0) ∧ argPoint ‖v e‖ θ = v e} := by
    refine (Ioo_infinite hlt).exists_notMem_finite (Finite.biUnion (toFinite E) fun e he => ?_)
    refine Set.Subsingleton.finite fun x hx y hy => ?_
    obtain ⟨-, k, hk⟩ := (argPoint_eq_iff (norm_pos_iff.2 (hv e he)) (norm_nonneg _)).1
      (hx.2.trans hy.2.symm)
    have k1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; nlinarith [hx.1.1, hy.1.2, Real.pi_pos]
    have k2 : (((-1) : ℤ) : ℝ) < k := by push_cast; nlinarith [hx.1.2, hy.1.1, Real.pi_pos]
    norm_cast at k1 k2
    obtain rfl : k = 0 := by omega
    simpa using hk.symm
  simp only [mem_iUnion, not_exists] at hfree
  have hfree' : ∀ e ∈ E, argPoint ‖v e‖ θ₀ ≠ v e := fun e he h => hfree e he ⟨hθ₀, h⟩
  -- the parameters of the last arc
  set φ₀ := π * ((θ₀ - M.lower 0) / (M.upper 0 - M.lower 0) - 1 / 2)
  have hφ₀ : φ₀ ∈ Ioo (-(π / 2)) (π / 2) := by
    have h1 : 0 < (θ₀ - M.lower 0) / (M.upper 0 - M.lower 0) :=
      div_pos (by linarith [hθ₀.1]) (by linarith)
    have h2 : (θ₀ - M.lower 0) / (M.upper 0 - M.lower 0) < 1 :=
      (div_lt_one (by linarith)).2 (by linarith [hθ₀.2])
    constructor <;> simp only [φ₀] <;> nlinarith [Real.pi_pos]
  set L := fderiv ℝ M.param.flat 0
  obtain ⟨w, hw⟩ : ∃ w, L w = (Circle.exp φ₀ : ℂ) :=
    (LinearMap.injective_iff_surjective (f := (L : ℂ →ₗ[ℝ] ℂ))).1 M.param.injective_fderiv_flat _
  have hwre : 0 < w.re := by
    by_contra! hle
    have := M.re_fderiv_nonneg (v := -w) (by simpa using hle)
    rw [map_neg, hw, Complex.neg_re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at this
    linarith [Real.cos_pos_of_mem_Ioo hφ₀]
  have hw0 : w ≠ 0 := fun e => by simp [e] at hwre
  set ψ₁ := w.arg
  have hψ₁ : |ψ₁| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hwre)
  have hdata : M.polarData (0, ψ₁) = (0, θ₀) := by
    have hexp : (Circle.exp ψ₁ : ℂ) = ‖w‖⁻¹ • w := by
      conv_rhs => arg 2; rw [← argPoint_norm_arg w]
      rw [argPoint, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw0), one_smul]
    have harg : (M.quotient (0, ψ₁)).arg = φ₀ := by
      rw [M.quotient_zero, hexp, map_smul, hw]
      exact arg_argPoint (inv_pos.2 (norm_pos_iff.2 hw0))
        ⟨by linarith [hφ₀.1, Real.pi_pos], by linarith [hφ₀.2, Real.pi_pos]⟩
    simp only [MonogonChart.polarData, zero_mul, harg, cornerAngle, φ₀]
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero, sub_add_cancel,
      div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne'), add_sub_cancel]
  have hgood : ∀ᶠ q in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 θ₀, 0 ≤ (argPoint q.1 q.2).re + cornerHeight m →
      cornerInv m (argPoint q.1 q.2) ∉ A.image := by
    filter_upwards [eventually_all.2 fun j => eventually_notMem_component A j M.mem_marked
      (θ₀ := θ₀) fun β h1 h2 => hfree' (j, β) ⟨h1, h2⟩] with q hq hre hA
    obtain ⟨j, hj⟩ := mem_iUnion.1 hA
    exact hq j hre hj
  have hdirs : ∀ᶠ θ in 𝓝 θ₀, ∀ e ∈ E, argPoint ‖v e‖ θ ≠ v e :=
    (toFinite E).eventually_all.2 fun e he =>
      ((contDiff_argPoint.continuous.comp (Continuous.prodMk_right ‖v e‖)).tendsto θ₀).eventually
        (isOpen_ne.mem_nhds (hfree' e he))
  obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 hgood
  have hmem₁ : ((0 : ℝ), ψ₁) ∈ M.flatDomain :=
    ⟨le_rfl, M.param.flatRadius_pos, mul_nonneg zero_le_two
      (Real.cos_nonneg_of_mem_Icc (abs_le.1 hψ₁.le)), hψ₁.le⟩
  have hnear : ∀ᶠ q in 𝓝[M.flatDomain] ((0 : ℝ), ψ₁),
      (0 < (M.polarData q).1 → pa (M.polarData q).1) ∧
        pb (M.polarData q).2 ∧ ∀ e ∈ E, argPoint ‖v e‖ (M.polarData q).2 ≠ v e := by
    have hc := (M.contDiffOn_polarData.continuousOn _ hmem₁).tendsto
    rw [hdata, nhds_prod_eq] at hc
    have h1 : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < x → pa x := eventually_nhdsWithin_iff.1 hpa
    exact hc.eventually ((h1.prod_mk (hpb.and hdirs)).mono fun _ hx => hx)
  obtain ⟨ν, hν, hνsub⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  set l₁ := min (min (ν / π) (1 - |ψ₁| * (2 / π))) 1
  have hψπ : |ψ₁| * (2 / π) < 1 := by
    rw [mul_div_assoc', div_lt_one Real.pi_pos]; linarith
  have hl₁ : 0 < l₁ := lt_min (lt_min (div_pos hν Real.pi_pos) (by linarith)) one_pos
  set ε := min l₁ (min (ν / 4) (M.param.flatRadius / 4))
  have hε : 0 < ε := lt_min hl₁ (lt_min (by positivity) (by linarith [M.param.flatRadius_pos]))
  have hψl : |ψ₁| ≤ (1 - l₁) * (π / 2) := by
    have h1 : l₁ ≤ 1 - |ψ₁| * (2 / π) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : |ψ₁| * (2 / π) * (π / 2) = |ψ₁| := by field_simp
    nlinarith [Real.pi_pos]
  have hs : IsSweep ε ψ₁ l₁ := ⟨hε, min_le_left _ _, min_le_right _ _, hψl⟩
  have hclose : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q : ℝ × ℝ, q = (sweepRadius ε t, sweepAngle ψ₁ l₁ t) →
      q ∈ M.flatDomain ∧ (0 < (M.polarData q).1 → pa (M.polarData q).1) ∧ pb (M.polarData q).2 ∧
        ∀ e ∈ E, argPoint ‖v e‖ (M.polarData q).2 ≠ v e := by
    rintro t ht _ rfl
    have hε4 : ε ≤ ν / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hεF : ε ≤ M.param.flatRadius / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hρ2 : sweepRadius ε t ≤ 2 * ε := by
      rw [sweepRadius]; nlinarith [Real.cos_le_one (sweepParam t)]
    have hq := M.mem_flatDomain hs ht (by linarith [M.param.flatRadius_pos])
    refine ⟨hq, hνsub ⟨?_, hq⟩⟩
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero,
      abs_of_nonneg (hs.radius_nonneg ht)]
    refine ⟨by linarith, ?_⟩
    rw [sweepAngle, add_sub_cancel_left, abs_mul, abs_of_pos hl₁]
    have h1 : l₁ ≤ ν / π := (min_le_left _ _).trans (min_le_left _ _)
    calc l₁ * |sweepParam t| ≤ ν / π * (π / 2) :=
          mul_le_mul h1 (sweepParam_mem ht) (abs_nonneg _) (div_pos hν Real.pi_pos).le
      _ = ν / 2 := by field_simp
      _ < ν := half_lt_self hν
  refine ⟨ε, ψ₁, l₁, hs, fun t ht => ?_, fun β k β' hk hm => ?_⟩
  · obtain ⟨hq, ha, hb, -⟩ := hclose t (Ioo_subset_Icc_self ht) _ rfl
    rw [MonogonChart.arc, sweepPoint,
      M.round_eq (q := (sweepRadius ε t, sweepAngle ψ₁ l₁ t)) hq]
    exact hpab (ha ((M.quotient_mem hq).2.2.2 (hs.radius_pos ht))) hb (M.polarData_mem hq).2.2.2
  · obtain ⟨-, -, -, hne⟩ := hclose (endParam β) (by cases β <;> simp [endParam]) _ rfl
    have := hne (k, β') ⟨hk, hm⟩
    rwa [sweepRadius_endParam] at this

/-- **A monogon is moved off a diagram**: an arc bounding a disc without marked points is isotopic
to a diagram with such an arc which meets a given diagram only at marked points and has no
direction in common with it. -/
theorem exists_isotopic_monogon_off {C : CurveDiagram S} (hn : C.numCurves = 1)
    {i : Fin C.numCurves} (hi : C.isArc i = true) (hd : C.BoundsDisc i 0) (A : CurveDiagram S) :
    ∃ C' : CurveDiagram S, C.IsIsotopic C' ∧
      (∃ j, C'.isArc j = true ∧ C'.BoundsDisc j 0) ∧ C'.image ∩ A.image ⊆ S.marked ∧
      ∀ x, Disjoint (A.directions x) (C'.directions x) := by
  obtain ⟨f, -, hfe, ⟨M⟩⟩ := exists_monogonChart hi hd
  set J := Complex.orthonormalBasisOneI.repr
  obtain ⟨ε, ψ₁, l₁, h₁, hoff, hne⟩ := M.exists_free_sweep A
  set σ := Real.smoothTransition
  have hsweep : ∀ s, IsSweep (1 - σ s + σ s * ε) (σ s * ψ₁) (1 - σ s + σ s * l₁) := fun s => by
    have h0 : 0 ≤ σ s := Real.smoothTransition.nonneg s
    have h1 : σ s ≤ 1 := Real.smoothTransition.le_one s
    refine ⟨?_, by nlinarith [h₁.2.1], by nlinarith [h₁.2.2.1], ?_⟩
    · rcases h1.lt_or_eq with h | h
      · nlinarith [h₁.1]
      · simp [h, h₁.1]
    · rw [abs_mul, abs_of_nonneg h0]
      nlinarith [mul_le_mul_of_nonneg_left h₁.2.2.2 h0]
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have e0 : σ 0 = 0 := Real.smoothTransition.zero
  have e1 : σ 1 = 1 := Real.smoothTransition.one
  have h₀ : IsSweep 1 0 1 := ⟨one_pos, le_rfl, le_rfl, by simp⟩
  set r := fun s => 1 - σ s + σ s * ε
  set ψ := fun s => σ s * ψ₁
  set l := fun s => 1 - σ s + σ s * l₁
  have hiso : (M.arcDiagram h₀).IsIsotopic (M.arcDiagram h₁) := by
    refine .rel _ _ ⟨fun _ s => M.arc (r s) (ψ s) (l s),
      ⟨fun _ => ?_, fun s => M.isTransverse_arc (hsweep s), fun _ t _ => ?_⟩, ?_⟩
    · exact M.contMDiffOn_arc (r := r) (ψ := ψ) (l := l)
        ((contDiff_const.sub hσ).add (hσ.mul contDiff_const)) (hσ.mul contDiff_const)
        ((contDiff_const.sub hσ).add (hσ.mul contDiff_const)) hsweep
    · simp [r, ψ, l, e0, MonogonChart.arcDiagram]
    · simp only [r, ψ, l, e1, sub_self, zero_add, one_mul]
      rfl
  have himg : C.image = (M.arcDiagram h₀).image := by
    rw [image_eq_component (D := M.arcDiagram h₀) rfl ⟨0, Nat.one_pos⟩,
      image_eq_component hn i, ← hfe, ← M.param.image_sphere]
    show _ = M.arc 1 0 1 '' Icc 0 1
    rw [M.image_arc h₀, sweepTurn_id, image_id]
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Ioo (0 : ℝ) 1 ∨ ∃ β, t = endParam β := fun t ht =>
    (mem_innerDomain_or_eq_endParam (c := true) (t := t) ht).imp id fun ⟨_, β, hb⟩ => ⟨β, hb⟩
  refine ⟨M.arcDiagram h₁, .trans _ _ _ (IsIsotopic.of_image_eq himg) hiso,
    ⟨⟨0, Nat.one_pos⟩, rfl, M.boundsDisc_arcDiagram h₁ _⟩, ?_, fun x => ?_⟩
  · rintro x ⟨hx, hA⟩
    obtain ⟨j, t, ht, rfl⟩ := mem_image.1 hx
    rcases hcases t ht with ht | ⟨β, rfl⟩
    · exact absurd hA (hoff t ht)
    · show M.arc _ _ _ (endParam β) ∈ (S.marked : Set S.carrier)
      rw [M.arc_endParam]
      exact M.mem_marked
  · refine Set.disjoint_left.2 ?_
    rintro u ⟨k, s, hs, rfl, rk, hrk, hsk, rfl⟩ ⟨j, t, ht, hx, rj, hrj, hsj, he⟩
    rcases hcases t ht with ht' | ⟨β, rfl⟩
    · exact hoff t ht' (by
        rw [show M.arc _ _ _ t = A.curve k s from hx]; exact apply_mem_image k hs)
    have hm : A.curve k s = C.curve i 0 := hx.symm.trans (M.arc_endParam _ _ _ β)
    obtain ⟨hk, β', rfl⟩ := (A.isTransverse.mem_marked_iff hs).1 (hm ▸ M.mem_marked)
    obtain ⟨c, hc, hev⟩ := M.endVelocity_arc h₁ β
    refine hne β k β' hk hm ?_
    have hsign : ∀ (γ : Bool) (r : ℝ),
        (endParam γ = 0 → 0 < r) ∧ (endParam γ = 1 → r < 0) →
        0 < r * (bif γ then (-1 : ℝ) else 1) := fun γ r hr => by
      cases γ
      · simpa using hr.1 rfl
      · simpa using hr.2 rfl
    refine eq_argPoint_of_smul (c := rj * (bif β then (-1 : ℝ) else 1) * c)
      (d := rk * (bif β' then (-1 : ℝ) else 1)) (mul_pos (hsign β rj (hsj rfl)) hc)
      (hsign β' rk (hsk hk)) ?_
    have e : (rj * (bif β then (-1 : ℝ) else 1)) • endVelocity S (M.arc ε ψ₁ l₁) β =
        (rk * (bif β' then (-1 : ℝ) else 1)) • endVelocity S (A.curve k) β' := by
      have hsq : ∀ (γ : Bool) (r : ℝ),
          r * (bif γ then (-1 : ℝ) else 1) * (bif γ then (-1 : ℝ) else 1) = r := fun γ r => by
        cases γ <;> simp
      rw [endVelocity, endVelocity, smul_smul, smul_smul, hsq, hsq]
      rw [hk] at he
      exact he.symm
    have e' := congrArg J.symm e
    rw [map_smul, map_smul, hev, argPoint, smul_smul] at e'
    exact e'

end CurveDiagram

end Canon.MarkedSurface

end
