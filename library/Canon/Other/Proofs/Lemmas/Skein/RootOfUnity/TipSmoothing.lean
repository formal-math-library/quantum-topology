import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.TipChart
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Smoothed tips and their straightening

A smoothing of the crossing of a loop of slope `u` with a tip by the step `v` is a tip that runs
once along the loop on the way. It is straightened linearly to the tip by the step `v ± u`, its
direction on the legs turning along with the sum.

## Main definitions

* `Canon.Skein.ShellTip.smoothTip`: the smoothed tip and its straightening.

## Main results

* `Canon.Skein.ShellTip.isTip_smoothTip`
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.Skein.ShellTip

open LineKink (Space)

/-- The vector `v` turned and stretched to `w`, as a complex number. -/
def stepQuot (v w : ℝ × ℝ) : ℂ := (⟨w.1, w.2⟩ : ℂ) / ⟨v.1, v.2⟩

/-- The angle from `v` to `w`. -/
def stepTurn (v w : ℝ × ℝ) : ℝ := Complex.arg (stepQuot v w)

/-- The step of a tip straightened by `r`, with the loop run in the sense `e`. -/
def turnedStep (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r : ℝ) : ℝ × ℝ := v + (r * e) • dir u

/-- The coordinates along the loop and the tip of a smoothed tip straightened by `r`. -/
def smoothCoord (e : ℤ) (r t : ℝ) : ℝ × ℝ :=
  (e * ((1 - r) * (phase t - cornerY (phase t)) + r * progress t),
    (1 - r) * cornerY (phase t) + r * (progress t - 1 / 2))

/-- The direction of the legs of a smoothed tip straightened by `r`. -/
def smoothDir (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r : ℝ) : ℝ :=
  stepAngle v + stepTurn v (turnedStep u v e r)

/-- The smoothed tip straightened by `r`. -/
def smoothTip (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r : ℝ) : ℝ → Space × Space :=
  tipArc (fun t => gridPoint c u v (smoothCoord e r t)) (smoothDir u v e r)
    (legAngle (firstAngle v + stepTurn v (turnedStep u v e r))
      (-stepAngle v - stepTurn v (turnedStep u v e r)))

variable {u : ℤ × ℤ} {v : ℝ × ℝ} {e : ℤ} {c : ℝ × ℝ} {r : ℝ}

lemma IsCross.ne_zero (h : IsCross u v) : (⟨v.1, v.2⟩ : ℂ) ≠ 0 := fun h0 =>
  h.step.ne_zero (Prod.ext (congrArg Complex.re h0) (congrArg Complex.im h0))

lemma turnedStep_zero (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) : turnedStep u v e 0 = v := by
  simp [turnedStep]

lemma IsCross.stepTurn_zero (h : IsCross u v) : stepTurn v (turnedStep u v e 0) = 0 := by
  rw [turnedStep_zero, stepTurn, stepQuot, div_self h.ne_zero, Complex.arg_one]

/-- The determinant of the tip and the straightened step. -/
lemma im_stepQuot (v w : ℝ × ℝ) :
    (stepQuot v w).im = (v.1 * w.2 - v.2 * w.1) / Complex.normSq ⟨v.1, v.2⟩ := by
  rw [stepQuot, Complex.div_im]
  ring

lemma det_turnedStep (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r : ℝ) :
    v.1 * (turnedStep u v e r).2 - v.2 * (turnedStep u v e r).1 =
      -(r * e) * ((u.1 : ℝ) * v.2 - u.2 * v.1) := by
  simp [turnedStep, dir]
  ring

lemma IsCross.stepQuot_mem_slitPlane (h : IsCross u v) (he : e = 1 ∨ e = -1) (r : ℝ) :
    stepQuot v (turnedStep u v e r) ∈ Complex.slitPlane := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [turnedStep_zero, stepQuot, div_self h.ne_zero]
    exact Complex.one_mem_slitPlane
  · refine .inr ?_
    rw [im_stepQuot, det_turnedStep]
    refine div_ne_zero (mul_ne_zero (neg_ne_zero.2 (mul_ne_zero hr ?_)) h.det_pos.ne')
      (Complex.normSq_pos.2 h.ne_zero).ne'
    rcases he with rfl | rfl <;> norm_num

lemma IsCross.contDiff_stepTurn (h : IsCross u v) (he : e = 1 ∨ e = -1) :
    ContDiff ℝ ∞ fun r => stepTurn v (turnedStep u v e r) := by
  have hw : ContDiff ℝ ∞ fun r : ℝ => turnedStep u v e r :=
    contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
  have hq : ContDiff ℝ ∞ fun r : ℝ => stepQuot v (turnedStep u v e r) := by
    have : (fun r : ℝ => stepQuot v (turnedStep u v e r)) = fun r =>
        ((((turnedStep u v e r).1 : ℝ) : ℂ) + ((turnedStep u v e r).2 : ℝ) * Complex.I) /
          ⟨v.1, v.2⟩ := funext fun r => by
      rw [stepQuot]; congr 1; exact (Complex.mk_eq_add_mul_I _ _)
    rw [this]
    exact ((Complex.ofRealCLM.contDiff.comp hw.fst).add
      ((Complex.ofRealCLM.contDiff.comp hw.snd).mul contDiff_const)).div_const _
  refine contDiff_iff_contDiffAt.2 fun r => ?_
  have hlog : ContDiffAt ℝ ∞ Complex.log (stepQuot v (turnedStep u v e r)) :=
    (Complex.contDiffAt_log (h.stepQuot_mem_slitPlane he r)).restrict_scalars ℝ
  have := Complex.imCLM.contDiff.contDiffAt.comp r (hlog.comp r hq.contDiffAt)
  refine this.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
  simp [stepTurn, Complex.log_im]

/-- The straightened step points in the direction of the legs. -/
lemma IsCross.exists_smoothDir (h : IsCross u v) (he : e = 1 ∨ e = -1) (r : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ turnedStep u v e r =
      (ρ * cos (smoothDir u v e r), ρ * sin (smoothDir u v e r)) := by
  set w := turnedStep u v e r
  set q := stepQuot v w with hq
  have hq0 : q ≠ 0 := Complex.slitPlane_ne_zero (h.stepQuot_mem_slitPlane he r)
  refine ⟨‖(⟨v.1, v.2⟩ : ℂ)‖ * ‖q‖, mul_pos (norm_pos_iff.2 h.ne_zero) (norm_pos_iff.2 hq0), ?_⟩
  have hw : (⟨w.1, w.2⟩ : ℂ) = ⟨v.1, v.2⟩ * q := by
    rw [hq, stepQuot, mul_div_cancel₀ _ h.ne_zero]
  have e1 : w.1 = v.1 * q.re - v.2 * q.im := by
    simpa [Complex.mul_re] using congrArg Complex.re hw
  have e2 : w.2 = v.1 * q.im + v.2 * q.re := by
    simpa [Complex.mul_im] using congrArg Complex.im hw
  have a1 := Complex.norm_mul_cos_arg (⟨v.1, v.2⟩ : ℂ)
  have a2 := Complex.norm_mul_sin_arg (⟨v.1, v.2⟩ : ℂ)
  have b1 := Complex.norm_mul_cos_arg q
  have b2 := Complex.norm_mul_sin_arg q
  set n := ‖(⟨v.1, v.2⟩ : ℂ)‖
  set α := Complex.arg (⟨v.1, v.2⟩ : ℂ) with hα
  have hdir : smoothDir u v e r = α + Complex.arg q := rfl
  rw [hdir, cos_add, sin_add]
  refine Prod.ext ?_ ?_ <;> simp only
  · linear_combination e1 - q.re * a1 - n * cos α * b1 + q.im * a2 + n * sin α * b2
  · linear_combination e2 - q.im * a1 - n * cos α * b2 - q.re * a2 - n * sin α * b1

/-! ### The path -/

lemma smoothCoord_of_le (e : ℤ) (r : ℝ) {t : ℝ} (h : t ≤ -1) :
    smoothCoord e r t = (e * (r * progress t), progress t - 1 / 2) := by
  obtain ⟨h1, h2⟩ := cornerY_phase_of_le h
  rw [smoothCoord, h2, h1]
  simp
  ring

lemma smoothCoord_of_ge (e : ℤ) (r : ℝ) {t : ℝ} (h : 1 ≤ t) :
    smoothCoord e r t = (e * (1 - r + r * progress t), progress t - 1 / 2) := by
  obtain ⟨h1, h2⟩ := cornerY_phase_of_ge h
  rw [smoothCoord, h2, h1]
  simp
  ring

lemma abs_smoothCoord_snd_le {t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h : |t| ≤ 1) :
    |(smoothCoord e r t).2| ≤ reach := by
  obtain ⟨a1, a2⟩ := abs_le.1 (abs_cornerY_le h)
  obtain ⟨b1, b2⟩ := abs_le.1 (abs_progress_sub_half_le h)
  obtain ⟨h0, h1⟩ := hr
  simp only [smoothCoord, abs_le]
  constructor <;> nlinarith

lemma smoothCoord_snd_of_one_le_abs (e : ℤ) (r : ℝ) {t : ℝ} (h : 1 ≤ |t|) :
    (smoothCoord e r t).2 = progress t - 1 / 2 := by
  rcases le_abs.1 h with h1 | h1
  · rw [smoothCoord_of_ge e r h1]
  · rw [smoothCoord_of_le e r (by linarith)]

lemma contDiff_smoothCoord (e : ℤ) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothCoord e p.1 p.2 := by
  have hY : ContDiff ℝ ∞ fun p : ℝ × ℝ => cornerY (phase p.2) :=
    contDiff_cornerY.comp (contDiff_phase.comp contDiff_snd)
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => progress p.2 := contDiff_progress.comp contDiff_snd
  exact (contDiff_const.mul (((contDiff_const.sub contDiff_fst).mul
    ((contDiff_phase.comp contDiff_snd).sub hY)).add (contDiff_fst.mul hp))).prodMk
      (((contDiff_const.sub contDiff_fst).mul hY).add
        (contDiff_fst.mul (hp.sub contDiff_const)))

lemma contDiff_gridPoint (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) :
    ContDiff ℝ ∞ (gridPoint c u v) :=
  (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)

lemma hasDerivAt_gridPoint_smoothCoord (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r t : ℝ) :
    HasDerivAt (fun t => gridPoint c u v (smoothCoord e r t))
      ((e * ((1 - r) * (deriv phase t - deriv (cornerY ∘ phase) t) + r * deriv progress t)) •
          dir u +
        ((1 - r) * deriv (cornerY ∘ phase) t + r * deriv progress t) • v) t := by
  have hp := (contDiff_phase.differentiable (by simp) t).hasDerivAt
  have hy := ((contDiff_cornerY.comp contDiff_phase).differentiable (by simp) t).hasDerivAt
  have hq := (contDiff_progress.differentiable (by simp) t).hasDerivAt
  exact ((((((hp.sub hy).const_mul (1 - r)).add (hq.const_mul r)).const_mul (e : ℝ)).smul_const
    (dir u)).const_add c).add
      (((hy.const_mul (1 - r)).add ((hq.sub_const (1 / 2)).const_mul r)).smul_const v)

/-- Away from the middle the smoothed path moves in the direction of its legs. -/
lemma deriv_gridPoint_smoothCoord (c : ℝ × ℝ) (u : ℤ × ℤ) (v : ℝ × ℝ) (e : ℤ) (r : ℝ) {t : ℝ}
    (h : 1 < |t|) :
    deriv (fun t => gridPoint c u v (smoothCoord e r t)) t =
      deriv progress t • turnedStep u v e r := by
  have hy : deriv (cornerY ∘ phase) t = deriv progress t := by
    have : cornerY ∘ phase =ᶠ[𝓝 t] fun x => progress x - 1 / 2 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with x (hx : 1 < |x|)
      rcases lt_abs.1 hx with h1 | h1
      · exact (cornerY_phase_of_ge h1.le).1
      · exact (cornerY_phase_of_le (by linarith)).1
    rw [this.deriv_eq, deriv_sub_const]
  have hp : deriv phase t = deriv progress t := by
    rcases lt_abs.1 h with h1 | h1
    · have : phase =ᶠ[𝓝 t] fun x => progress x + 1 / 2 := by
        filter_upwards [eventually_gt_nhds h1] with x hx
        exact phase_of_ge (by linarith)
      rw [this.deriv_eq, deriv_add_const]
    · have : phase =ᶠ[𝓝 t] fun x => progress x - 1 / 2 := by
        filter_upwards [eventually_lt_nhds (show t < -1 by linarith)] with x hx
        exact phase_of_le (by linarith)
      rw [this.deriv_eq, deriv_sub_const]
  rw [(hasDerivAt_gridPoint_smoothCoord c u v e r t).deriv, hy, hp, turnedStep]
  module

lemma IsCross.deriv_ne_zero (h : IsCross u v) (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) 1)
    {t : ℝ} (ht : |t| < 2) :
    deriv (fun t => gridPoint c u v (smoothCoord e r t)) t ≠ 0 := by
  intro h0
  rw [(hasDerivAt_gridPoint_smoothCoord c u v e r t).deriv] at h0
  set X := (1 - r) * (deriv phase t - deriv (cornerY ∘ phase) t) + r * deriv progress t with hX
  set Y := (1 - r) * deriv (cornerY ∘ phase) t + r * deriv progress t with hY
  have e1 : e * X * u.1 + Y * v.1 = 0 := by simpa [dir] using congrArg Prod.fst h0
  have e2 : e * X * u.2 + Y * v.2 = 0 := by simpa [dir] using congrArg Prod.snd h0
  have hY0 : Y = 0 := (mul_eq_zero.1 (show Y * ((u.1 : ℝ) * v.2 - u.2 * v.1) = 0 by
    linear_combination (u.1 : ℝ) * e2 - (u.2 : ℝ) * e1)).resolve_right h.det_pos.ne'
  have hX0 : X = 0 := by
    have := (mul_eq_zero.1 (show e * X * ((u.1 : ℝ) * v.2 - u.2 * v.1) = 0 by
      linear_combination v.2 * e1 - v.1 * e2)).resolve_right h.det_pos.ne'
    rcases he with rfl | rfl <;> simpa using this
  have hpos : 0 < X + Y := by
    rw [show X + Y = (1 - r) * deriv phase t + 2 * r * deriv progress t by rw [hX, hY]; ring]
    have h1 := deriv_phase_pos ht
    have h2 := deriv_progress_pos ht
    obtain ⟨r0, r1⟩ := hr
    rcases r0.eq_or_lt with h' | h'
    · simp [← h', h1]
    · have := mul_pos h' h2
      have := mul_nonneg (sub_nonneg.2 r1) h1.le
      linarith
  linarith

/-- The straightened smoothed tips are tips. -/
lemma isTip_smoothTip (h : IsCross u v) (he : e = 1 ∨ e = -1) (hr : r ∈ Icc (0 : ℝ) 1) {R : ℝ} :
    IsTip R (smoothTip c u v e r) := by
  have hγ : ContDiff ℝ ∞ fun t => gridPoint c u v (smoothCoord e r t) :=
    (contDiff_gridPoint c u v).comp
      ((contDiff_smoothCoord e).comp (contDiff_const.prodMk contDiff_id))
  refine isTip_tipArc hγ (contDiff_legAngle _ _) (fun t ht => ?_)
    fun s t _ _ hL ⟨m, hm⟩ ⟨n, hn⟩ => ?_
  · rcases le_or_gt |t| 1 with h1 | h1
    · exact .inl ⟨h1, legAngle_of_abs_le_one _ _ h1, h.deriv_ne_zero he hr ht⟩
    · obtain ⟨ρ, hρ, e'⟩ := h.exists_smoothDir he r
      refine .inr ⟨deriv progress t * ρ, mul_pos (deriv_progress_pos ht) hρ, ?_⟩
      rw [deriv_gridPoint_smoothCoord c u v e r h1, e']
      simp [mul_assoc]
  have e' : ∀ z : ℝ, shellPoint !₂[(gridPoint c u v (smoothCoord e r s)).1,
      (gridPoint c u v (smoothCoord e r s)).2, z] = shellPoint !₂[(gridPoint c u v
        (smoothCoord e r t)).1, (gridPoint c u v (smoothCoord e r t)).2, z] := fun z =>
    shellPoint_eq_iff.2 ⟨⟨⟨m, by simpa using hm⟩, n, by simpa using hn⟩, rfl⟩
  obtain ⟨ha, ha'⟩ := reach_mem
  rcases legHeight_eq_cases hL with ⟨hs, ht⟩ | rfl | ⟨ht, rfl⟩
  · have hY := abs_smoothCoord_snd_le (e := e) hr hs
    have hY' := abs_smoothCoord_snd_le (e := e) hr ht
    obtain ⟨eY, ⟨k, hk⟩, -⟩ := h.of_shellPoint_eq
      (show |(smoothCoord e r s).2 - (smoothCoord e r t).2| < 1 from
        (abs_sub _ _).trans_lt (by linarith)) (e' 0)
    refine straight_injective hr hs ht eY ?_
    simp only [smoothCoord] at hk
    rcases he with rfl | rfl
    · exact ⟨k, by simpa using hk⟩
    · exact ⟨-k, by push_cast at hk ⊢; linarith⟩
  · rfl
  · exfalso
    have hts : 1 ≤ |(-t)| := by rw [abs_neg]; exact ht.le
    have hY : (smoothCoord e r (-t)).2 = 1 / 2 - progress t := by
      rw [smoothCoord_snd_of_one_le_abs e r hts, progress_neg]; ring
    have hY' : (smoothCoord e r t).2 = progress t - 1 / 2 :=
      smoothCoord_snd_of_one_le_abs e r ht.le
    rcases lt_or_ge |t| 2 with h2 | h2
    · obtain ⟨eY, -, -⟩ := h.of_shellPoint_eq
        (show |(smoothCoord e r (-t)).2 - (smoothCoord e r t).2| < 1 by
          rw [hY, hY', abs_lt]
          obtain ⟨a, b⟩ := abs_lt.1 h2
          constructor
          · have : progress t < 1 := by
              calc progress t < progress 2 := progress_strictMonoOn ⟨a.le, b.le⟩
                    (right_mem_Icc.2 (by norm_num)) b
                _ = 1 := progress_of_ge le_rfl
            linarith
          · have : 0 < progress t := by
              calc (0 : ℝ) = progress (-2) := (progress_of_le le_rfl).symm
                _ < progress t := progress_strictMonoOn (left_mem_Icc.2 (by norm_num))
                    ⟨a.le, b.le⟩ a
            linarith) (e' 0)
      have := reach_le_abs_progress_sub_half ht.le
      rw [show progress t - 1 / 2 = 0 by linarith, abs_zero] at this
      linarith
    · obtain ⟨j, hj⟩ := h.half
      have key : ∃ (k i : ℤ), (1 : ℝ) / 2 = k + i := by
        rcases le_abs.1 h2 with h3 | h3
        · rw [smoothCoord_of_le e r (by linarith), smoothCoord_of_ge e r (by linarith),
            progress_of_le (by linarith), progress_of_ge h3] at hn
          refine ⟨-(j + e * u.2), -n, ?_⟩
          simp [gridPoint, dir] at hn
          push_cast
          linarith
        · rw [smoothCoord_of_ge e r (by linarith), smoothCoord_of_le e r (by linarith),
            progress_of_ge (by linarith), progress_of_le (by linarith)] at hn
          refine ⟨-(j + e * u.2), n, ?_⟩
          simp [gridPoint, dir] at hn
          push_cast
          linarith
      obtain ⟨k, i, hki⟩ := key
      have : ((2 * (k + i) : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
      have := Int.cast_inj.1 this
      omega

end Canon.Skein.ShellTip
