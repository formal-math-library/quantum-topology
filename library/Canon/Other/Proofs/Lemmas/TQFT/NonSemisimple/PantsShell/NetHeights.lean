import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.CapBall
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.NetPlane
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Polar

/-!
# The net of the shell by heights

Every arc of the net but the turning leg changes its height strictly monotonically, and so does
the arc outside the large sphere: the three outer ones fall from the height of the right sphere to
that of the left one beyond the lane `19/10`, the middle arc and the leg to the right sphere rise,
and the leg to the left sphere rises to one maximum and then falls.

## Main results

* `Canon.PantsShell.rate_rightOuter`, `Canon.PantsShell.rate_shellArc_zero`
* `Canon.PantsShell.rate_shellCap`, `Canon.PantsShell.lt_laneOf_shellCap`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff ComplexConjugate

namespace Canon.PantsShell

open RoundPants (step)

theorem re_div_neg_iff {η ζ : ℂ} (h : η ≠ 0) :
    (ζ / η).re < 0 ↔ ζ.re * η.re + ζ.im * η.im < 0 := by
  rw [div_re, ← add_div, div_lt_iff₀ (normSq_pos.2 h), zero_mul]

/-- The rate of the height along lanes and heights. -/
theorem re_rate_planePos {u w : ℝ → ℝ} {u' w' t : ℝ} (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) :
    (deriv (fun s ↦ planePos (u s) (w s)) t / planePos (u t) (w t)).re = w' := by
  rw [(hasDerivAt_planePos hu hw).deriv, mul_div_assoc, div_self (planePos_ne_zero _ _), mul_one]
  rw [show (1 : ℂ) + (u t : ℂ) ^ 2 = ((1 + u t ^ 2 : ℝ) : ℂ) by push_cast; rfl]
  simp [div_re, normSq_apply, pow_two]

theorem rate_shellArc_one (t : ℝ) :
    (deriv (shellArc 1) t / shellArc 1 t).re = 2 * sphereHeight :=
  re_rate_planePos (hasDerivAt_const t middleLane)
    ((((hasDerivAt_id' t).const_mul (2 * sphereHeight)).const_add (-sphereHeight)).congr_deriv
      (mul_one _))

theorem rate_shellArc_four (t : ℝ) :
    (deriv (shellArc 4) t / shellArc 4 t).re = 1 - 2 * (9 / 10 + sphereHeight) * t :=
  re_rate_planePos (hasDerivAt_leftLane t) (hasDerivAt_leftHeight t)

theorem rate_shellArc_five (t : ℝ) :
    (deriv (shellArc 5) t / shellArc 5 t).re = sphereHeight + 1 / 10 :=
  re_rate_planePos
    (((contDiff_bend_shell.differentiable (by simp) t).hasDerivAt.const_mul
      (legLane - 9 / 5)).const_add (9 / 5))
    ((((hasDerivAt_id' t).const_mul (sphereHeight + 1 / 10)).const_add (-1 / 10)).congr_deriv
      (mul_one _))

/-- The arc to the large sphere falls in height. -/
theorem rate_rightOuter {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv rightOuter t / rightOuter t).re < 0 := by
  obtain ⟨h, hneg, hd⟩ := exists_hasDerivAt_outerHeight ht
  obtain ⟨h₁, h₂⟩ := outerHeight_mem ht
  have hA := outerHeight_one_mem.1
  have hB := outerHeight_zero_mem.2
  obtain ⟨⟨hXR, hXL⟩, hR8⟩ := re_rightOuter_mem ht
  have hs3 := sqrt_three_mem
  set H := outerHeight t with hH
  set R := √(25 / 9 - (H - 4 / 3) ^ 2) with hR
  set L := 13 * √3 / 9 * H with hL
  set X := -(rightOuter t).re with hX
  have hR0 : 0 < R := by linarith
  have hb : HasDerivAt bend (deriv bend t) t :=
    (contDiff_bend_shell.differentiable (by simp) t).hasDerivAt
  have hb' : 0 ≤ deriv bend t :=
    (show Monotone bend from fun x y hxy ↦
      Real.smoothTransition.monotone (by linarith)).deriv_nonneg
  have hbm := bend_mem t
  have hr : HasDerivAt (fun s ↦ -√(25 / 9 - (outerHeight s - 4 / 3) ^ 2)) ((H - 4 / 3) / R * h) t :=
    ((((hd.sub_const (4 / 3)).pow 2).const_sub (25 / 9)).sqrt (radicand_pos t).ne').neg.congr_deriv
      (by simp only [← hH, Pi.pow_apply]; rw [← hR]; field_simp; ring)
  have hre := ((hb.const_sub 1).mul (hd.const_mul (-(13 * √3 / 9)))).add (hb.mul hr)
  have hder := (hre.ofReal_comp.add (hd.ofReal_comp.mul_const I)).deriv
  rw [re_div_neg_iff (fun e ↦ (im_rightOuter_pos t).ne' (by rw [e]; rfl)),
    show deriv rightOuter t = _ from hder, im_rightOuter, show (rightOuter t).re = -X by simp [hX]]
  simp only [← hH, ← hR, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im]
  -- the field to the height outweighs the circle's
  have hk : 0 ≤ (1 - bend t) * (13 * √3 / 9) := mul_nonneg (by linarith [hbm.2]) (by positivity)
  have hmain : 0 < H - X * bend t * ((H - 4 / 3) / R) := by
    rcases le_or_gt H (4 / 3) with hle | hgt
    · have : X * bend t * ((H - 4 / 3) / R) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hbm.1)
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hR0.le)
      linarith
    · have h3 : (H - 4 / 3) / R ≤ 1 / 20 := by rw [div_le_iff₀ hR0]; linarith
      have h4 : X * bend t * ((H - 4 / 3) / R) ≤ X * 1 * (1 / 20) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbm.2 (by linarith)) h3
          (div_nonneg (by linarith) hR0.le) (by linarith)
      nlinarith [show L ≤ 4 by rw [hL]; nlinarith [hs3.2, hs3.1]]
  have hXh : 0 ≤ X * ((1 - bend t) * (13 * √3 / 9)) := mul_nonneg (by linarith) hk
  have hRL : R ≤ L := by linarith
  have hsq : 0 ≤ X * deriv bend t * (13 * √3 / 9 * H - R) :=
    mul_nonneg (mul_nonneg (by linarith) hb') (by rw [← hL]; linarith)
  linarith [mul_neg_of_pos_of_neg hmain hneg, mul_nonpos_of_nonneg_of_nonpos hXh hneg.le]

/-- The mirrored arc falls from the large sphere to the left one. -/
theorem rate_shellArc_zero {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv (shellArc 0) t / shellArc 0 t).re < 0 := by
  have hne : rightOuter (1 - t) ≠ 0 := fun e ↦ (im_rightOuter_pos _).ne' (by rw [e]; rfl)
  have hρ := ((contDiff_rightOuter.differentiable (by simp) (1 - t)).hasDerivAt.scomp t
    ((hasDerivAt_id' t).const_sub 1))
  have hc : HasDerivAt (fun s ↦ conj (rightOuter (1 - s)))
      (conj ((-1 : ℝ) • deriv rightOuter (1 - t))) t :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hρ
  have hd : deriv (shellArc 0) t = _ := (hc.inv ((map_ne_zero _).2 hne)).deriv
  have e : deriv (shellArc 0) t / shellArc 0 t =
      conj (deriv rightOuter (1 - t) / rightOuter (1 - t)) := by
    have := (map_ne_zero (starRingEnd ℂ)).2 hne
    rw [hd, shellArc_zero_apply, map_div₀]
    simp
    field_simp
  rw [e, conj_re]
  exact rate_rightOuter ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem log_norm_shellArc_zero (t : ℝ) :
    Real.log ‖shellArc 0 t‖ = -Real.log ‖rightOuter (1 - t)‖ := by
  rw [shellArc_zero_apply, norm_inv, Complex.norm_conj, Real.log_inv]

theorem laneOf_shellArc_zero (t : ℝ) : laneOf (shellArc 0 t) = laneOf (rightOuter (1 - t)) := by
  have hn : 0 < normSq (rightOuter (1 - t)) :=
    normSq_pos.2 fun e ↦ (im_rightOuter_pos _).ne' (by rw [e]; rfl)
  rw [shellArc_zero_eq, laneOf, laneOf, div_ofReal_im, div_ofReal_re, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hn.le, ← add_div, div_div_div_cancel_right₀ hn.ne']

theorem lt_laneOf_of_far {η : ℂ} (h0 : 0 < η.im) (h : η.im < -η.re) : 19 / 10 < laneOf η := by
  rw [← planePos_laneOf h0.ne', planePos_re, planePos_im, ← neg_div] at h
  have hu := laneOf_pos h0
  set u := laneOf η
  set e := Real.exp (Real.log ‖η‖)
  have h' := (div_lt_div_iff_of_pos_right (show (0 : ℝ) < 1 + u ^ 2 by positivity)).1 h
  have : 2 * u < u ^ 2 - 1 :=
    (mul_lt_mul_iff_of_pos_left (Real.exp_pos (Real.log ‖η‖))).1 (by linarith)
  nlinarith

/-! ### The arc outside -/

theorem halfAngle_lt : BallArc.halfAngle < Real.pi / 2 :=
  Real.arcsin_lt_pi_div_two.2 (by norm_num)

theorem capAngle_mem_Ioo (t : ℝ) : capAngle t ∈ Ioo 0 Real.pi := by
  obtain ⟨h0, h1⟩ := capAngle_mem t
  constructor <;> linarith [BallArc.halfAngle_pos]

theorem im_capArc_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (capArc t).im := by
  have hb := (RoundPants.bend_mem ht).2
  have := Real.sin_pos_of_pos_of_lt_pi (capAngle_mem_Ioo t).1 (capAngle_mem_Ioo t).2
  have : 0 < 1 - RoundPants.bend t := by linarith
  rw [capArc, im_ofReal_mul, exp_ofReal_mul_I_im]
  positivity

theorem im_shellCap_pos {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (shellCap t).im := by
  have hq := im_capArc_pos (t := 1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set q := capArc (1 - t) with hq'
  have hn : (√3 : ℂ) - q ≠ 0 := fun e ↦ hq.ne' (by simp [← sub_eq_zero.1 e])
  have e : (shellCap t).im = 2 * √3 * q.im / normSq ((√3 : ℂ) - q) := by
    rw [shellCap, ← hq', toShellSlice, div_im]
    simp
    ring
  rw [e]
  exact div_pos (by positivity) (normSq_pos.2 hn)

theorem lt_laneOf_shellCap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 19 / 10 < laneOf (shellCap t) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hq := im_capArc_pos ht'
  obtain ⟨hb0, hb1⟩ := RoundPants.bend_mem ht'
  have hn4 : (16 : ℝ) ≤ normSq (capArc (1 - t)) := by
    have h4 : (4 : ℝ) ≤ 4 / (1 - RoundPants.bend (1 - t)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    rw [capArc, map_mul, normSq_ofReal, ← Complex.sq_norm, norm_exp_ofReal_mul_I]
    nlinarith
  have him := im_shellCap_pos ht
  set η := shellCap t with hη
  have h16 : 16 ≤ normSq (ofShellSlice η) := by
    rw [hη, shellCap, ofShellSlice_toShellSlice fun e ↦ hq.ne' (by simp [e])]
    exact hn4
  have hd : 0 ≤ normSq (η + 1) := normSq_nonneg _
  have hle : 13 * normSq η + 38 * η.re + 13 ≤ 0 := by
    nlinarith [(normSq_ofShellSlice (ne_neg_one_of_im_pos him)).1]
  have hu := laneOf_pos him
  rw [← planePos_laneOf him.ne', normSq_planePos, planePos_re] at hle
  set u := laneOf η
  set e := Real.exp (Real.log ‖η‖)
  have he : 0 < e := Real.exp_pos _
  have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [show 13 * e ^ 2 + 38 * (e * (1 - u ^ 2) / (1 + u ^ 2)) + 13 =
    (13 * (e - 1) ^ 2 * (1 + u ^ 2) + e * (64 - 12 * u ^ 2)) / (1 + u ^ 2) by field_simp; ring,
    div_le_iff₀ h2] at hle
  have : 64 - 12 * u ^ 2 ≤ 0 := by
    nlinarith [mul_nonneg (sq_nonneg (e - 1)) h2.le]
  nlinarith

/-- The arc outside falls in height. -/
theorem rate_shellCap {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (deriv shellCap t / shellCap t).re < 0 := by
  set s := 1 - t with hs
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hb0, hb1⟩ := RoundPants.bend_mem hs'
  have hb1' : 0 < 1 - RoundPants.bend s := by linarith
  have hStep := RoundPants.hasDerivAt_step s
  have hst' : 0 ≤ deriv step s := RoundPants.monotone_step.deriv_nonneg
  have hbend : HasDerivAt RoundPants.bend
      (1 - 2 * step s + (1 - 2 * s) * deriv step s) s :=
    ((hasDerivAt_id' s).add ((((hasDerivAt_id' s).const_mul 2).const_sub 1).mul hStep)).congr_deriv
      (by ring)
  set b' := 1 - 2 * step s + (1 - 2 * s) * deriv step s with hb'
  set R := 4 / (1 - RoundPants.bend s) with hR
  set a := b' / (1 - RoundPants.bend s) with ha
  set θ' := -(Real.pi - 2 * BallArc.halfAngle) * deriv step s with hθ'
  have hR' : HasDerivAt (fun v ↦ 4 / (1 - RoundPants.bend v)) (R * a) s :=
    ((hasDerivAt_const s (4 : ℝ)).div (hbend.const_sub 1) hb1'.ne').congr_deriv (by
      rw [hR, ha]; field_simp; ring)
  have hang : HasDerivAt capAngle θ' s :=
    ((hStep.const_mul (Real.pi - 2 * BallArc.halfAngle)).const_sub
      (Real.pi - BallArc.halfAngle)).congr_deriv (neg_mul _ _).symm
  have hq : HasDerivAt capArc (((a : ℂ) + θ' * I) * capArc s) s :=
    (hR'.ofReal_comp.mul ((hang.ofReal_comp.mul_const I).cexp)).congr_deriv (by
      simp [capArc, ← hR]; ring)
  set q := capArc s with hq'
  have hqi := im_capArc_pos hs'
  have hne : (√3 : ℂ) - q ≠ 0 := fun e ↦ hqi.ne' (by
    rw [← hq', ← sub_eq_zero.1 e]; simp)
  have hne' : (√3 : ℂ) + q ≠ 0 := fun e ↦ hqi.ne' (by
    rw [← hq', eq_neg_of_add_eq_zero_right e]; simp)
  have hT : HasDerivAt toShellSlice (2 * √3 / (√3 - q) ^ 2) q :=
    (((hasDerivAt_id' q).const_add (√3 : ℂ)).div ((hasDerivAt_id' q).const_sub (√3 : ℂ))
      hne).congr_deriv (by ring)
  have hcap : deriv shellCap t = _ :=
    (hT.comp t ((hq.scomp_of_eq t ((hasDerivAt_id' t).const_sub 1) hs))).deriv
  have e : deriv shellCap t / shellCap t =
      ((-(2 * √3) : ℝ) : ℂ) * (((a : ℂ) + θ' * I) * q * (3 - conj q ^ 2)) /
        ((normSq (3 - q ^ 2) : ℝ) : ℂ) := by
    have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
    have hq3 : (3 : ℂ) - q ^ 2 ≠ 0 := by
      rw [← h3, sq_sub_sq]; exact mul_ne_zero hne' hne
    have hc3 : (3 : ℂ) - conj q ^ 2 ≠ 0 := fun e ↦ hq3 (by
      simpa [map_ofNat] using congrArg (starRingEnd ℂ) e)
    rw [hcap, shellCap, ← hs, ← hq', toShellSlice, normSq_eq_conj_mul_self, map_sub, map_pow,
      map_ofNat]
    push_cast
    simp only [Complex.real_smul, ofReal_neg, ofReal_one]
    field_simp
    linear_combination (((a : ℂ) + θ' * I) * q) * h3
  rw [e, div_ofReal_re, re_ofReal_mul]
  have hq3 : 0 < normSq (3 - q ^ 2) := normSq_pos.2 fun e ↦ by
    have h3 : (√3 : ℂ) ^ 2 = 3 := by exact_mod_cast sqrt_three_sq
    rw [← h3, sq_sub_sq] at e
    exact mul_ne_zero hne' hne e
  refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by
    have : (0 : ℝ) < √3 := by positivity
    linarith) ?_) hq3
  set c := Real.cos (capAngle s)
  set S := Real.sin (capAngle s) with hS
  have hS0 : 0 < S := Real.sin_pos_of_pos_of_lt_pi (capAngle_mem_Ioo s).1 (capAngle_mem_Ioo s).2
  have hval : (((a : ℂ) + θ' * I) * q * (3 - conj q ^ 2)).re =
      R * (a * c) * (3 - R ^ 2) - θ' * R * S * (3 + R ^ 2) := by
    have := Real.sin_sq_add_cos_sq (capAngle s)
    simp [hq', capArc, ← hR, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, pow_two]
    simp only [c, hS]
    linear_combination (-(a * R ^ 3 * Real.cos (capAngle s)) -
      θ' * R ^ 3 * Real.sin (capAngle s)) * this
  rw [hval]
  have hR4 : 4 ≤ R := by rw [hR, le_div_iff₀ hb1']; linarith
  have hha := halfAngle_lt
  have hhalf : step (1 / 2) = 1 / 2 := by
    have := RoundPants.step_one_sub (1 / 2); norm_num at this; linarith
  have hlt : ∀ {x : ℝ}, x < 1 / 2 → step x < 1 / 2 := fun hx ↦
    smoothTransition_lt_half (by linarith)
  rcases lt_trichotomy s (1 / 2) with hl | hl | hl
  · have hst := hlt hl
    have hb'' : 0 < b' := by rw [hb']; nlinarith
    have hc : c < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt
      (by rw [capAngle]; nlinarith) (by linarith [(capAngle_mem_Ioo s).2, Real.pi_pos])
    have hac : a * c < 0 := mul_neg_of_pos_of_neg (div_pos hb'' hb1') hc
    have hθ : θ' ≤ 0 := by rw [hθ']; nlinarith
    linarith [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith : 0 < R) hac)
      (by nlinarith : 3 - R ^ 2 < 0), mul_nonneg (neg_nonneg.2 hθ)
        (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R) hS0.le)
          (by positivity : (0 : ℝ) ≤ 3 + R ^ 2))]
  · have hc : c = 0 := by
      simp only [c, capAngle, hl, hhalf]
      rw [show Real.pi - BallArc.halfAngle - (Real.pi - 2 * BallArc.halfAngle) * (1 / 2) =
        Real.pi / 2 by ring, Real.cos_pi_div_two]
    have hd2 : 0 < deriv step s := by
      rw [show deriv step s = _ from
        ((Real.smoothTransition.contDiff.differentiable (n := 1) one_ne_zero _).hasDerivAt.comp s
          (((hasDerivAt_id' s).sub_const (3 / 10)).const_mul (5 / 2))).deriv]
      exact mul_pos (deriv_smoothTransition_pos (by rw [hl]; norm_num) (by rw [hl]; norm_num))
        (by norm_num)
    have hθ : θ' < 0 := by rw [hθ']; nlinarith
    rw [hc]
    nlinarith [mul_pos (neg_pos.2 hθ) (mul_pos (mul_pos (by linarith : 0 < R) hS0)
      (by positivity : 0 < 3 + R ^ 2))]
  · have hst := hlt (x := 1 - s) (by linarith)
    rw [RoundPants.step_one_sub] at hst
    have hb'' : b' < 0 := by rw [hb']; nlinarith
    have hc : 0 < c := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(capAngle_mem_Ioo s).1, Real.pi_pos], by rw [capAngle]; nlinarith⟩
    have hac : a * c < 0 := mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hb'' hb1') hc
    have hθ : θ' ≤ 0 := by rw [hθ']; nlinarith
    linarith [mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by linarith : 0 < R) hac)
      (by nlinarith : 3 - R ^ 2 < 0), mul_nonneg (neg_nonneg.2 hθ)
        (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ R) hS0.le)
          (by positivity : (0 : ℝ) ≤ 3 + R ^ 2))]

/-! ### Where the outer arcs meet -/

theorem capArc_zero_one : capArc 0 = ⟨-16 / 5, 12 / 5⟩ ∧ capArc 1 = ⟨16 / 5, 12 / 5⟩ := by
  have h : RoundPants.bend 0 = 0 ∧ RoundPants.bend 1 = 0 := by
    constructor <;> simp [RoundPants.bend]; norm_num
  have h0 : capAngle 0 = Real.pi - BallArc.halfAngle := by simp [capAngle]
  have h1 : capAngle 1 = BallArc.halfAngle := by simp [capAngle]; ring
  constructor <;> apply Complex.ext <;>
    simp [capArc, h0, h1, h.1, h.2, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im,
      BallArc.sin_halfAngle, BallArc.cos_halfAngle, -ofReal_sub] <;> norm_num

theorem shellCap_zero : shellCap 0 = shellArc 2 1 := by
  rw [shellCap, sub_zero, capArc_zero_one.2, ← netArc_outer_end.2]
  exact toShellSlice_ofShellSlice (ne_neg_one_of_im_pos (im_shellArc_pos (by decide) 1))

theorem shellCap_one : shellCap 1 = shellArc 0 0 := by
  have e : netArc 0 0 = ⟨-16 / 5, 12 / 5⟩ := by
    rw [netArc_zero_eq, sub_zero, netArc_outer_end.2]
    apply Complex.ext <;> simp; norm_num
  rw [shellCap, sub_self, capArc_zero_one.1, ← e]
  exact toShellSlice_ofShellSlice (ne_neg_one_of_im_pos (im_shellArc_pos (by decide) 0))

theorem laneOf_rightOuter_zero : laneOf (rightOuter 0) = outerLane := by
  have hs := sqrt_three_sq
  have hH : 0 < outerHeight 0 := by linarith [(outerHeight_bounds 0).1]
  have hn : ‖rightOuter 0‖ = 14 * √3 / 9 * outerHeight 0 := by
    rw [rightOuter_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH.le,
      Complex.norm_def]
    congr 1
    rw [Real.sqrt_eq_iff_eq_sq (normSq_nonneg _) (by positivity)]
    simp [normSq_apply]
    linear_combination (-1 / 3 : ℝ) * hs
  rw [laneOf, hn, rightOuter_zero]
  simp [outerLane]
  field_simp
  linear_combination (-3 : ℝ) * hs

theorem log_norm_rightOuter_zero : Real.log ‖rightOuter 0‖ = sphereHeight := by
  have hs := sqrt_three_sq
  have : normSq (rightOuter 0) = (2 + √3) ^ 2 := by
    rw [rightOuter_zero, outerHeight_zero]
    simp [normSq_apply]
    linear_combination (√3 + 2) ^ 2 * (169 * √3 ^ 2 + 588) / 1764 * hs
  rw [Complex.norm_def, this, Real.sqrt_sq two_add_sqrt_three_pos.le]
  rfl

/-! ### The outer strand keeps below the lane eight -/

theorem laneOf_eq_sub_div {η : ℂ} (h : η.im ≠ 0) : laneOf η = (‖η‖ - η.re) / η.im := by
  have := norm_add_re_pos h
  rw [laneOf, div_eq_div_iff this.ne' h]
  have e := Complex.sq_norm η
  rw [normSq_apply] at e
  linear_combination -e

theorem laneOf_rightOuter_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : laneOf (rightOuter t) < 8 := by
  obtain ⟨⟨hXR, hXL⟩, hR8⟩ := re_rightOuter_mem ht
  have hH := (outerHeight_bounds t).1
  have him := im_rightOuter t
  have hs := sqrt_three_mem
  rw [laneOf_eq_sub_div (im_rightOuter_pos t).ne', div_lt_iff₀ (im_rightOuter_pos t)]
  have := Complex.norm_le_abs_re_add_abs_im (rightOuter t)
  rw [abs_of_neg (show (rightOuter t).re < 0 by linarith), abs_of_pos (im_rightOuter_pos t), him]
    at this
  rw [him]
  nlinarith [mul_lt_mul_of_pos_right hs.2 (show (0 : ℝ) < outerHeight t by linarith)]

theorem laneOf_shellCap_lt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : laneOf (shellCap t) < 8 := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  set s := 1 - t with hs
  have hq := im_capArc_pos ht'
  obtain ⟨hb0, hb1⟩ := RoundPants.bend_mem ht'
  set R := 4 / (1 - RoundPants.bend s) with hR
  have hR0 : 0 < R := div_pos (by norm_num) (by linarith)
  have hR8 : R ≤ 8 := by rw [hR, div_le_iff₀ (by linarith)]; linarith
  have hsin : 3 / 5 ≤ Real.sin (capAngle s) := by
    obtain ⟨h0, h1⟩ := RoundPants.step_mem s
    have hα0 := BallArc.halfAngle_pos
    have hα1 := halfAngle_lt
    have hπ := Real.pi_pos
    have key : ∀ x ∈ Icc BallArc.halfAngle (Real.pi / 2), 3 / 5 ≤ Real.sin x := fun x hx ↦
      BallArc.sin_halfAngle.symm.trans_le
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hx.2 hx.1)
    rcases le_total (capAngle s) (Real.pi / 2) with h | h
    · exact key _ ⟨by rw [capAngle]; nlinarith, h⟩
    · rw [← Real.sin_pi_sub]
      exact key _ ⟨by rw [capAngle]; nlinarith, by linarith⟩
  set q := capArc s with hq'
  have hqn : ‖q‖ = R := by
    rw [hq', capArc, norm_mul, Complex.norm_real, norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg hR0.le]
  have hqi : q.im = R * Real.sin (capAngle s) := by
    rw [hq', capArc, im_ofReal_mul, exp_ofReal_mul_I_im]
  have hn : (√3 : ℂ) - q ≠ 0 := fun e ↦ hq.ne' (by simp [← sub_eq_zero.1 e])
  set N := normSq ((√3 : ℂ) - q) with hN'
  have hN : 0 < N := normSq_pos.2 hn
  have h3 := sqrt_three_sq
  have hsq : q.re ^ 2 + q.im ^ 2 = R ^ 2 := by
    rw [← hqn, Complex.sq_norm, normSq_apply]; ring
  have hcap : shellCap t = ((√3 : ℂ) + q) / ((√3 : ℂ) - q) := rfl
  have hre : (shellCap t).re * N = 3 - R ^ 2 := by
    rw [hcap, div_re, ← add_div, ← hN', div_mul_cancel₀ _ hN.ne']
    simp
    linear_combination h3 - hsq
  have him : (shellCap t).im * N = 2 * √3 * q.im := by
    rw [hcap, div_im, ← sub_div, ← hN', div_mul_cancel₀ _ hN.ne']
    simp
    ring
  have hnorm : ‖shellCap t‖ * N = ‖(√3 : ℂ) + q‖ * ‖(√3 : ℂ) - q‖ := by
    have hne := norm_ne_zero_iff.2 hn
    rw [hcap, norm_div, hN', ← Complex.sq_norm]
    field_simp
  have hle : ‖(√3 : ℂ) + q‖ * ‖(√3 : ℂ) - q‖ ≤ 3 + R ^ 2 := by
    have h1 : ‖(√3 : ℂ) + q‖ ^ 2 + ‖(√3 : ℂ) - q‖ ^ 2 = 2 * (3 + R ^ 2) := by
      simp [Complex.sq_norm, normSq_apply]
      linear_combination 2 * h3 + 2 * hsq
    nlinarith [sq_nonneg (‖(√3 : ℂ) + q‖ - ‖(√3 : ℂ) - q‖)]
  rw [laneOf_eq_sub_div (im_shellCap_pos ht).ne', div_lt_iff₀ (im_shellCap_pos ht)]
  refine lt_of_mul_lt_mul_right (a := N) ?_ hN.le
  rw [sub_mul, hnorm, hre, mul_assoc, him, hqi]
  have : R * R < 8 * (√3 * (R * Real.sin (capAngle s))) := by
    have h : 8 < 8 * (√3 * (3 / 5)) := by linarith [sqrt_three_mem.1]
    have h' := mul_le_mul_of_nonneg_left hsin (show (0 : ℝ) ≤ 8 * √3 * R by positivity)
    calc R * R ≤ 8 * R := mul_le_mul_of_nonneg_right hR8 hR0.le
      _ < 8 * (√3 * (3 / 5)) * R := mul_lt_mul_of_pos_right h hR0
      _ ≤ _ := by linarith
  nlinarith

end Canon.PantsShell

end
