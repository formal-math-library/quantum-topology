/-
The motion of the band of the second half of the picture of the S-move.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Torus.HolePath

/-!
# The turned straightening

The band of the second half is straightened as that of the first and then turned clockwise by a
quarter about the round disc, so that its last stage differs from that of the first by the
quarter turn of the torus.  The two steps follow one another, so the centre of the hole runs
along the real axis to the origin before the turn begins.

## Main definitions and results

* `BordismPresentation.ModularFunctor.turnedMotion`: the motion.
* `BordismPresentation.ModularFunctor.turnedMotion_centre_im`: the path of the centre of the
  hole.
* `BordismPresentation.ModularFunctor.torusPoint_turnedMotion`: the last stage.
-/

open Set Function Metric Filter RibbonGraphB
open scoped ContDiff Topology

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The straightening followed by the clockwise quarter turn. -/
def turnedMotion (t : ℝ) (y : ℂ) : ℂ :=
  smoothTurn (-(smoothStep (1 / 2) 1 t * (Real.pi / 2)))
    (holeMotion (smoothStep 0 (1 / 2) t) y)

/-- The turns by the multiples of an angle form a supported family. -/
theorem isSupportedFamily_smoothTurn {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (ha0 : a 0 = 0) :
    Manifold.IsSupportedFamily holeSquare fun t y => smoothTurn (a t) y := by
  refine ⟨contDiff_smoothTurn.comp ((ha.comp contDiff_fst).prodMk contDiff_snd),
    fun y => by simp only [ha0, smoothTurn_zero],
    ⟨fun t y => smoothTurn (-a t) y,
      contDiff_smoothTurn.comp ((ha.neg.comp contDiff_fst).prodMk contDiff_snd),
      fun t y => ⟨smoothTurn_neg _ y, by simpa using smoothTurn_neg (-a t) y⟩⟩,
    closedBall 0 (1 / 5), isCompact_closedBall _ _, fun y hy => ?_, fun t y hy => ?_⟩
  · rw [mem_closedBall_zero_iff] at hy
    exact ⟨by linarith [Complex.abs_re_le_norm y], by linarith [Complex.abs_im_le_norm y]⟩
  · rw [mem_closedBall_zero_iff, not_le] at hy
    exact smoothTurn_of_ge _ hy.le

theorem isSupportedFamily_turnedMotion :
    Manifold.IsSupportedFamily holeSquare turnedMotion := by
  have h1 := isSupportedFamily_smoothTurn
    ((contDiff_smoothStep (1 / 2) 1).mul (contDiff_const (c := Real.pi / 2))).neg
    (by rw [smoothStep_of_le (by norm_num) (by norm_num), zero_mul, neg_zero])
  exact h1.comp (isSupportedFamily_holeMotion.reparam (contDiff_smoothStep 0 (1 / 2))
    (smoothStep_of_le (by norm_num) le_rfl))

theorem turnedMotion_one (y : ℂ) :
    turnedMotion 1 y = smoothTurn (-(Real.pi / 2)) (holeMotion 1 y) := by
  rw [turnedMotion, smoothStep_of_ge (by norm_num) le_rfl,
    smoothStep_of_ge (by norm_num) (by norm_num), one_mul]

/-- Once straightened the hole is centred at the origin. -/
theorem holeMotion_one_centre : holeMotion 1 (holeCoord 0) = 0 := by
  have h : holeMotion 1 (holeCoord 0) = -(1 / 10 : ℝ) • holeParam (holeCoord 0) :=
    exists_holeMotion.choose_spec.2.1.self_of_nhdsSet _ holeCoord_zero_mem
  rw [h, holeParam_holeCoord (by simp), smul_zero]

/-- The turn leaves the centre alone: it begins when the centre is at the origin. -/
theorem turnedMotion_centre (t : ℝ) :
    turnedMotion t (holeCoord 0) = holeMotion (smoothStep 0 (1 / 2) t) (holeCoord 0) := by
  rcases le_total t (1 / 2) with h | h
  · rw [turnedMotion, smoothStep_of_le (by norm_num) h, zero_mul, neg_zero, smoothTurn_zero]
  · rw [turnedMotion, smoothStep_of_ge (a := (0 : ℝ)) (by norm_num) h, holeMotion_one_centre]
    simp [smoothTurn]

/-- The centre of the hole stays on the real axis. -/
theorem turnedMotion_centre_im (t : ℝ) : (turnedMotion t (holeCoord 0)).im = 0 := by
  rw [turnedMotion_centre, holeMotion_centre_im]

/-- At the centre of the hole the straightening keeps the vertical direction. -/
theorem fderiv_holeMotion_centre_I (t : ℝ) :
    ∃ k : ℝ, 0 < k ∧ fderiv ℝ (holeMotion t) (holeCoord 0) Complex.I = k * Complex.I := by
  obtain ⟨s, hs, h⟩ := exists_holeMotion_centre t
  have hmem : holeCoord 0 ∈ holeRegion := holeCoord_mem (by simp)
  obtain ⟨hd, -⟩ := inner_fderiv_holeSegment_pos hs hmem Complex.I_ne_zero
  have him : (holeFactor (bandLog (holeCoord 0))).im = 0 := by
    have e : bandLog (holeCoord 0) = ((bandWidth * (holeCoord 0).re : ℝ) : ℂ) := by
      rw [bandLog_apply, holeCoord_zero_im, mul_zero]
      apply Complex.ext <;> simp
    rw [holeFactor, e, ← Complex.ofReal_cosh]
    simp [Complex.div_im, -Complex.ofReal_cosh, -Complex.ofReal_mul]
  have hv : (fderiv ℝ (holeMotion t) (holeCoord 0) Complex.I).re = 0 := by
    rw [h.fderiv_eq, hd.fderiv, (hasFDerivAt_holeParam hmem).fderiv]
    rw [bandLog_apply] at him
    simp [him, Complex.mul_re]
  refine ⟨_, im_fderiv_holeMotion_centre_I_pos t, ?_⟩
  apply Complex.ext <;> simp [hv]

/-- At the centre of the hole the derivative turns the vertical vector with the turn. -/
theorem fderiv_turnedMotion_centre_I (t : ℝ) :
    ∃ k : ℝ, 0 < k ∧ fderiv ℝ (turnedMotion t) (holeCoord 0) Complex.I =
      ⟨k * Real.sin (smoothStep (1 / 2) 1 t * (Real.pi / 2)),
        k * Real.cos (smoothStep (1 / 2) 1 t * (Real.pi / 2))⟩ := by
  obtain ⟨k, hk, he⟩ := fderiv_holeMotion_centre_I (smoothStep 0 (1 / 2) t)
  refine ⟨k, hk, ?_⟩
  have hd := ((isSupportedFamily_holeMotion.contDiff (smoothStep 0 (1 / 2) t)).differentiable
    (by simp) (holeCoord 0)).hasFDerivAt
  set θ := smoothStep (1 / 2) 1 t * (Real.pi / 2) with hθ
  rcases le_total t (1 / 2) with h | h
  · have h0 : θ = 0 := by rw [hθ, smoothStep_of_le (by norm_num) h, zero_mul]
    rw [show turnedMotion t = holeMotion (smoothStep 0 (1 / 2) t) from funext fun y => by
      rw [turnedMotion, smoothStep_of_le (by norm_num) h, zero_mul, neg_zero, smoothTurn_zero],
      he, h0]
    apply Complex.ext <;> simp
  · have hs : smoothStep 0 (1 / 2) t = 1 := smoothStep_of_ge (by norm_num) h
    have hev : turnedMotion t =ᶠ[𝓝 (holeCoord 0)] fun y =>
        Complex.exp ((-θ : ℝ) * Complex.I) • holeMotion (smoothStep 0 (1 / 2) t) y := by
      have hc := (isSupportedFamily_holeMotion.contDiff (smoothStep 0 (1 / 2) t)).continuous
      filter_upwards [(hc.tendsto (holeCoord 0)).eventually
        (closedBall_mem_nhds_of_mem (show holeMotion (smoothStep 0 (1 / 2) t) (holeCoord 0) ∈
          ball (0 : ℂ) (3 / 20) by rw [hs, holeMotion_one_centre]; norm_num))] with y hy
      rw [dist_zero_right] at hy
      rw [turnedMotion, smoothTurn_of_le _ hy, smul_eq_mul, mul_comm]
    rw [hev.fderiv_eq, (hd.fun_const_smul (Complex.exp ((-θ : ℝ) * Complex.I))).fderiv]
    simp only [smul_apply, smul_eq_mul, he]
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Real.sin_neg, Real.cos_neg] <;> ring

/-- A turn descends from the closed square to the torus. -/
theorem torusPoint_smoothTurn_congr (θ : ℝ) {u v : ℂ} (hu : |u.re| ≤ 1 / 2 ∧ |u.im| ≤ 1 / 2)
    (hv : |v.re| ≤ 1 / 2 ∧ |v.im| ≤ 1 / 2) (h : torusPoint u = torusPoint v) :
    torusPoint (smoothTurn θ u) = torusPoint (smoothTurn θ v) := by
  have key : ∀ w : ℂ, |w.re| ≤ 1 / 2 ∧ |w.im| ≤ 1 / 2 →
      torusPoint (smoothTurn θ w) = torusPoint (smoothTurn θ (centredLift (torusPoint w))) := by
    intro w hw
    rcases centredLift_eq_or hw with e | ⟨h1, h2⟩
    · rw [e]
    · have out : ∀ z : ℂ, |z.re| = 1 / 2 ∨ |z.im| = 1 / 2 → smoothTurn θ z = z := fun z hz => by
        refine smoothTurn_of_ge _ ?_
        rcases hz with hz | hz <;>
          linarith [Complex.abs_re_le_norm z, Complex.abs_im_le_norm z]
      rw [out _ h1, out _ h2, torusPoint_centredLift]
  rw [key u hu, key v hv, h]

/-- Where the quarter turn carries the first straightening, there the turned straightening is the
first one turned by a right angle. -/
theorem torusPoint_turnedMotion {y y' : ℂ} (hy : |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2)
    (hy' : |y'.re| ≤ 1 / 2 ∧ |y'.im| ≤ 1 / 2)
    (h : quarterTorus (torusPoint (holeMotion 1 y)) = torusPoint (holeMotion 1 y')) :
    torusPoint (turnedMotion 1 y') = torusPoint (-Complex.I * holeMotion 1 y) := by
  have hkeep : ∀ y : ℂ, |y.re| ≤ 1 / 2 ∧ |y.im| ≤ 1 / 2 →
      |(holeMotion 1 y).re| ≤ 1 / 2 ∧ |(holeMotion 1 y).im| ≤ 1 / 2 := fun y hy => by
    by_cases hs : y ∈ holeSquare
    · obtain ⟨h1, h2⟩ := isSupportedFamily_holeMotion.mapsTo 1 hs
      exact ⟨h1.le, by linarith⟩
    · rwa [isSupportedFamily_holeMotion.eq_of_notMem 1 hs]
  obtain ⟨hw1, hw2⟩ := hkeep y hy
  rw [quarterTorus_torusPoint hw1 hw2, quarterPlane] at h
  set w := smoothTurn (Real.pi / 2) (holeMotion 1 y) with hw
  have hwb : |w.re| ≤ 1 / 2 ∧ |w.im| ≤ 1 / 2 := by
    rcases le_total (1 / 5) ‖holeMotion 1 y‖ with h5 | h5
    · rw [hw, smoothTurn_of_ge _ h5]
      exact ⟨hw1, hw2⟩
    · have hn : ‖w‖ ≤ 1 / 5 := (norm_smoothTurn _ _).trans_le h5
      exact ⟨by linarith [Complex.abs_re_le_norm w], by linarith [Complex.abs_im_le_norm w]⟩
  have e : -(Complex.I * w) = -Complex.I * w := by ring
  rw [e] at h
  rw [turnedMotion_one, torusPoint_smoothTurn_congr _ (hkeep y' hy')
    (by simpa using hwb.symm) h.symm]
  congr 1
  conv_rhs => rw [← smoothTurn_neg (Real.pi / 2) (holeMotion 1 y), ← hw]
  simp only [smoothTurn, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_I, one_mul]
  ring

end BordismPresentation.ModularFunctor

end
