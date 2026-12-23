import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Crossing.Profiles
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.CylinderLoop

/-!
# A loop with a vertical piece

A loop on the unit cylinder keeps the angle zero while its height passes the middle, and goes once
round otherwise. Its framing, horizontal there, turns along that piece as a full twist of the
cylinder over a small disc would turn it, and is constant elsewhere.

## Main definitions

* `Canon.kinkShare`, `Canon.CylinderProfile.kink`

## Main results

* `Canon.CylinderProfile.kink_piece`
-/

noncomputable section

open Set Real Filter Topology
open scoped ContDiff

namespace Canon

open LayerCrossing (phase phase_eq contDiff_phase)

/-- The share of the turn done along the piece, as a function of the parameter near zero. -/
def kinkStep (u : ℝ) : ℝ :=
  if |u| ≤ 1 / 4 then smoothTransition ((3 * sin (2 * π * u) + 1) / 2)
  else if 0 < u then 1 else 0

/-- The share of the turn, one more in each period. -/
def kinkShare (t : ℝ) : ℝ := ⌊t + 1 / 2⌋ + kinkStep (t - ⌊t + 1 / 2⌋)

/-- The time warp that keeps the phase still on a sixth on either side of the integers. -/
def kinkTime (t : ℝ) : ℝ := t + sin (2 * π * t) / 16

lemma sin_ge_half_of_mem {u : ℝ} (h : 1 / 12 ≤ u) (h' : u ≤ 1 / 4) :
    1 / 2 ≤ sin (2 * π * u) := by
  rw [← sin_pi_div_six]
  exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by nlinarith [pi_pos])
    (by nlinarith [pi_pos])

lemma kinkStep_eq_one {u : ℝ} (h : 1 / 12 ≤ u) : kinkStep u = 1 := by
  unfold kinkStep
  split_ifs with h1 h2
  · exact smoothTransition.one_of_one_le
      (by linarith [sin_ge_half_of_mem h (abs_le.1 h1).2])
  · rfl
  · linarith

lemma kinkStep_eq_zero {u : ℝ} (h : u ≤ -(1 / 12)) : kinkStep u = 0 := by
  unfold kinkStep
  split_ifs with h1 h2
  · refine smoothTransition.zero_of_nonpos ?_
    have := sin_ge_half_of_mem (u := -u) (by linarith) (by linarith [(abs_le.1 h1).1])
    rw [mul_neg, sin_neg] at this
    linarith
  · linarith
  · rfl

lemma kinkShare_eq {t : ℝ} (n : ℤ) (h : |t - n| ≤ 3 / 4) :
    kinkShare t = n + kinkStep (t - n) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hf := Int.floor_le (t + 1 / 2)
  have hg := Int.lt_floor_add_one (t + 1 / 2)
  have hlo : n - 1 ≤ ⌊t + 1 / 2⌋ := Int.le_floor.2 (by push_cast; linarith)
  have hhi : ⌊t + 1 / 2⌋ < n + 2 := Int.floor_lt.2 (by push_cast; linarith)
  rcases show ⌊t + 1 / 2⌋ = n - 1 ∨ ⌊t + 1 / 2⌋ = n ∨ ⌊t + 1 / 2⌋ = n + 1 by omega with
    e | e | e <;> rw [kinkShare, e] <;> rw [e] at hf hg <;> push_cast at hf hg ⊢
  · rw [kinkStep_eq_one (u := t - (n - 1)) (by linarith),
      kinkStep_eq_zero (u := t - n) (by linarith)]
    ring
  · rw [kinkStep_eq_zero (u := t - (n + 1)) (by linarith),
      kinkStep_eq_one (u := t - n) (by linarith)]
    ring

lemma kinkShare_add_one (t : ℝ) : kinkShare (t + 1) = kinkShare t + 1 := by
  rw [kinkShare, kinkShare, show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, Int.floor_add_one]
  push_cast
  rw [show t + 1 - (⌊t + 1 / 2⌋ + 1) = t - ⌊t + 1 / 2⌋ by ring]
  ring

lemma contDiff_kinkShare : ContDiff ℝ ∞ kinkShare := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set n := ⌊x + 1 / 2⌋
  have hf := Int.floor_le (x + 1 / 2)
  have hg := Int.lt_floor_add_one (x + 1 / 2)
  rcases lt_or_ge |x - n| (1 / 4) with h | h
  · have hs : ContDiff ℝ ∞ fun y : ℝ =>
        (n : ℝ) + smoothTransition ((3 * sin (2 * π * (y - n)) + 1) / 2) :=
      contDiff_const.add (smoothTransition.contDiff.comp (by fun_prop))
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt (continuous_id.sub continuous_const).abs continuous_const).mem_nhds
      h] with y (hy : |y - (n : ℝ)| < 1 / 4)
    rw [kinkShare_eq n (hy.le.trans (by norm_num)), kinkStep, if_pos hy.le]
  · rcases le_abs'.1 h with h | h
    · refine (contDiffAt_const (c := (n : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (n : ℝ) - 3 / 4 < x by linarith)
        (show x < n - 1 / 12 by linarith)] with y hy
      rw [kinkShare_eq n (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
        kinkStep_eq_zero (by linarith [hy.2]), add_zero]
    · refine (contDiffAt_const (c := (n : ℝ) + 1)).congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (show (n : ℝ) + 1 / 12 < x by linarith)
        (show x < n + 3 / 4 by linarith)] with y hy
      rw [kinkShare_eq n (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩),
        kinkStep_eq_one (by linarith [hy.1])]

lemma contDiff_kinkTime : ContDiff ℝ ∞ kinkTime := by
  unfold kinkTime
  fun_prop

lemma kinkTime_add_one (t : ℝ) : kinkTime (t + 1) = kinkTime t + 1 := by
  rw [kinkTime, kinkTime, show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi]
  ring

lemma hasDerivAt_kinkTime (t : ℝ) :
    HasDerivAt kinkTime (1 + 2 * π * cos (2 * π * t) / 16) t :=
  ((hasDerivAt_id t).add ((((hasDerivAt_id t).const_mul (2 * π)).sin).div_const 16)).congr_deriv
    (by simp; ring)

lemma deriv_kinkTime_pos (t : ℝ) : 0 < deriv kinkTime t := by
  rw [(hasDerivAt_kinkTime t).deriv]
  nlinarith [neg_one_le_cos (2 * π * t), pi_pos, pi_le_four]

lemma strictMono_kinkTime : StrictMono kinkTime := strictMono_of_deriv_pos deriv_kinkTime_pos

lemma kinkTime_add_int (t : ℝ) (n : ℤ) : kinkTime (t + n) = kinkTime t + n := by
  rw [kinkTime, kinkTime, show 2 * π * (t + n) = 2 * π * t + n * (2 * π) by ring,
    sin_add_int_mul_two_pi]
  ring

/-- Away from the quarters round an integer the phase of the warped time is rising. -/
lemma kinkTime_mem {t : ℝ} (n : ℤ) (h : t ∈ Icc ((n : ℝ) + 1 / 4) (n + 3 / 4)) :
    kinkTime t ∈ Ioo ((n : ℝ) + 1 / 4) (n + 3 / 4) := by
  have h1 : kinkTime (1 / 4) = 1 / 4 + 1 / 16 := by
    rw [kinkTime, show 2 * π * (1 / 4) = π / 2 by ring, sin_pi_div_two]
  have h3 : kinkTime (3 / 4) = 3 / 4 - 1 / 16 := by
    rw [kinkTime, show 2 * π * (3 / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
    ring
  have ha := strictMono_kinkTime.monotone h.1
  have hb := strictMono_kinkTime.monotone h.2
  rw [add_comm (n : ℝ), kinkTime_add_int, h1] at ha
  rw [add_comm (n : ℝ), kinkTime_add_int, h3] at hb
  constructor <;> linarith

/-- Near an integer the warped time stays within a quarter of it. -/
lemma abs_lt_of_kinkTime {t : ℝ} {n : ℤ} (h : |kinkTime t - n| ≤ 1 / 4) : |t - n| < 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_lt]
  constructor
  · by_contra! h'
    have := strictMono_kinkTime.monotone (show t ≤ ((n - 1 : ℤ) : ℝ) + 3 / 4 by push_cast; linarith)
    have := (kinkTime_mem (n - 1) (t := ((n - 1 : ℤ) : ℝ) + 3 / 4) ⟨by linarith, le_rfl⟩).2
    push_cast at *
    linarith
  · by_contra! h'
    have := strictMono_kinkTime.monotone (show (n : ℝ) + 1 / 4 ≤ t by linarith)
    have := (kinkTime_mem n (t := (n : ℝ) + 1 / 4) ⟨le_rfl, by linarith⟩).1
    linarith

/-- The phase rises once in each period. -/
lemma phase_add_one (x : ℝ) : phase (x + 1) = phase x + 1 := by
  rw [phase, phase, Int.fract_add_one, Int.floor_add_one]
  push_cast
  ring

lemma phase_add_int (x : ℝ) (n : ℤ) : phase (x + n) = phase x + n := by
  rw [phase, phase, Int.fract_add_intCast, Int.floor_add_intCast]
  push_cast
  ring

lemma deriv_phase (x : ℝ) :
    deriv phase x = deriv smoothTransition (2 * (Int.fract x - 1 / 4)) * 2 := by
  have e : phase =ᶠ[𝓝 x] fun y => (⌊x⌋ : ℝ) + smoothTransition (2 * (y - ⌊x⌋ - 1 / 4)) := by
    filter_upwards [Ioo_mem_nhds (show (⌊x⌋ : ℝ) - 1 / 4 < x by linarith [Int.floor_le x])
      (show x < ⌊x⌋ + 5 / 4 by linarith [Int.lt_floor_add_one x])] with y hy
    exact phase_eq _ ⟨hy.1.le, hy.2.le⟩
  have hs : HasDerivAt (fun y : ℝ => 2 * (y - ⌊x⌋ - 1 / 4)) 2 x := by
    exact ((((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ)).sub_const (1 / 4)).const_mul
      (2 : ℝ)).congr_deriv (mul_one _)
  rw [e.deriv_eq]
  exact (((smoothTransition.contDiff (n := ⊤)).differentiable (by simp) _).hasDerivAt.comp x hs
    |>.const_add _).deriv

/-- Times of equal phase are equal or near the same integer. -/
lemma phase_inj {x y : ℝ} (h : phase x = phase y) :
    x = y ∨ ∃ n : ℤ, |x - n| ≤ 1 / 4 ∧ |y - n| ≤ 1 / 4 := by
  have key : ∀ z : ℝ, (∃ n : ℤ, |z - n| ≤ 1 / 4 ∧ phase z = n) ∨
      1 / 4 < Int.fract z ∧ Int.fract z < 3 / 4 ∧
        (⌊z⌋ : ℝ) < phase z ∧ phase z < ⌊z⌋ + 1 := fun z => by
    have hz := Int.fract_add_floor z
    have h0 := Int.fract_nonneg z
    have h1 := Int.fract_lt_one z
    rcases le_or_gt (Int.fract z) (1 / 4) with h | h
    · refine .inl ⟨⌊z⌋, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
      rw [phase, smoothTransition.zero_of_nonpos (by linarith), add_zero]
    rcases le_or_gt (3 / 4) (Int.fract z) with h' | h'
    · refine .inl ⟨⌊z⌋ + 1, abs_le.2 ⟨by push_cast; linarith, by push_cast; linarith⟩, ?_⟩
      rw [phase, smoothTransition.one_of_one_le (by linarith)]
      push_cast; rfl
    refine .inr ⟨h, h', ?_, ?_⟩ <;> rw [phase]
    · linarith [smoothTransition.pos_of_pos (show 0 < 2 * (Int.fract z - 1 / 4) by linarith)]
    · linarith [smoothTransition.lt_one_of_lt_one
        (show 2 * (Int.fract z - 1 / 4) < 1 by linarith)]
  have hno : ∀ (n m : ℤ) (p : ℝ), (m : ℝ) < p → p < m + 1 → p ≠ n := fun n m p h1 h2 e => by
    rw [e] at h1 h2
    have a : m < n := Int.cast_lt.1 h1
    have b : n < m + 1 := Int.cast_lt.1 (by push_cast; exact h2)
    omega
  rcases key x with ⟨n, hn, hnx⟩ | ⟨hx0, hx1, hx2, hx3⟩ <;>
    rcases key y with ⟨m, hm, hmy⟩ | ⟨hy0, hy1, hy2, hy3⟩
  · obtain rfl : n = m := Int.cast_injective (α := ℝ) (hnx.symm.trans (h.trans hmy))
    exact .inr ⟨n, hn, hm⟩
  · exact absurd (h.symm.trans hnx) (hno n _ _ hy2 hy3)
  · exact absurd (h.trans hmy) (hno m _ _ hx2 hx3)
  · left
    have e : ⌊x⌋ = ⌊y⌋ := by
      rw [← h] at hy2 hy3
      have a : ⌊x⌋ < ⌊y⌋ + 1 := Int.cast_lt.1 (show (⌊x⌋ : ℝ) < ((⌊y⌋ + 1 : ℤ) : ℝ) by
        push_cast; linarith)
      have b : ⌊y⌋ < ⌊x⌋ + 1 := Int.cast_lt.1 (show (⌊y⌋ : ℝ) < ((⌊x⌋ + 1 : ℤ) : ℝ) by
        push_cast; linarith)
      omega
    rw [phase, phase, e] at h
    have := smoothTransition_strictMonoOn.injOn
      (show 2 * (Int.fract x - 1 / 4) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (show 2 * (Int.fract y - 1 / 4) ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩)
      (add_left_cancel h)
    linarith [Int.fract_add_floor x, Int.fract_add_floor y, congrArg (fun k : ℤ => (k : ℝ)) e]

namespace CylinderProfile

/-- The loop with a vertical piece at angle zero, its framing making `m` turns along it. -/
def kink (m : ℤ) : CylinderProfile where
  angle t := 2 * π * phase (kinkTime t)
  height t := sin (2 * π * t)
  turn t := m * (2 * π) * kinkShare t
  degree := m
  smooth_angle := contDiff_const.mul (contDiff_phase.comp contDiff_kinkTime)
  smooth_height := by fun_prop
  smooth_turn := contDiff_const.mul contDiff_kinkShare
  angle_add_one t := by simp only [kinkTime_add_one, phase_add_one]; ring
  height_periodic t := by
    show sin _ = sin _
    rw [show 2 * π * (t + 1) = 2 * π * t + 2 * π by ring, sin_add_two_pi]
  turn_add_one t := by simp only [kinkShare_add_one]; ring
  deriv_angle_nonneg t := by
    have hd := ((((contDiff_phase.differentiable (by simp) (kinkTime t)).hasDerivAt).comp t
      (hasDerivAt_kinkTime t)).const_mul (2 * π)).deriv
    simp only [Function.comp_apply] at hd
    rw [hd, deriv_phase, ← (hasDerivAt_kinkTime t).deriv]
    have := (deriv_kinkTime_pos t).le
    have := smoothTransition.monotone.deriv_nonneg (x := 2 * (Int.fract (kinkTime t) - 1 / 4))
    positivity
  regular t := by
    by_cases hc : cos (2 * π * t) = 0
    · refine .inl ?_
      have hd := ((((contDiff_phase.differentiable (by simp) (kinkTime t)).hasDerivAt).comp t
        (hasDerivAt_kinkTime t)).const_mul (2 * π)).deriv
      simp only [Function.comp_apply] at hd
      rw [hd, deriv_phase, ← (hasDerivAt_kinkTime t).deriv]
      have hu : 1 / 4 ≤ Int.fract t ∧ Int.fract t ≤ 3 / 4 := by
        have e : cos (2 * π * Int.fract t) = 0 := by
          rw [Int.fract, show 2 * π * (t - ⌊t⌋) = 2 * π * t - ⌊t⌋ * (2 * π) by ring,
            cos_sub_int_mul_two_pi, hc]
        have h0 := Int.fract_nonneg t
        have h1 := Int.fract_lt_one t
        constructor <;> by_contra! h
        · exact (cos_pos_of_mem_Ioo (x := 2 * π * Int.fract t)
            ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).ne' e
        · refine (cos_pos_of_mem_Ioo (x := 2 * π * Int.fract t - 2 * π)
            ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩).ne' ?_
          rwa [cos_sub_two_pi]
      have ht := Int.fract_add_floor t
      obtain ⟨a, b⟩ := kinkTime_mem (t := t) ⌊t⌋ ⟨by linarith [hu.1], by linarith [hu.2]⟩
      have hfl : ⌊kinkTime t⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
      have := deriv_smoothTransition_pos (x := 2 * (Int.fract (kinkTime t) - 1 / 4))
        (by rw [Int.fract, hfl]; linarith) (by rw [Int.fract, hfl]; linarith)
      have := deriv_kinkTime_pos t
      positivity
    · refine .inr ?_
      rw [show deriv (fun t => sin (2 * π * t)) t = cos (2 * π * t) * (2 * π) from
        (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).sin.deriv]
      exact mul_ne_zero hc two_pi_pos.ne'
  injective s t hz hc hs := by
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc hs :
        ((2 * π * phase (kinkTime s) : ℝ) : Real.Angle) = (2 * π * phase (kinkTime t) : ℝ))
    have hk' : phase (kinkTime (s + (-k : ℤ))) = phase (kinkTime t) := by
      rw [kinkTime_add_int, phase_add_int]
      apply mul_left_cancel₀ two_pi_pos.ne'
      push_cast
      linear_combination hk
    refine ⟨-k, ?_⟩
    rcases phase_inj hk' with e | ⟨n, hn, hm⟩
    · exact (strictMono_kinkTime.injective e).symm
    · have a := abs_lt.1 (abs_lt_of_kinkTime hn)
      have b := abs_lt.1 (abs_lt_of_kinkTime hm)
      have hz' : sin (2 * π * (s + (-k : ℤ) - n)) = sin (2 * π * (t - n)) := by
        rw [show 2 * π * (s + ((-k : ℤ) : ℝ) - n) = 2 * π * s - ((k + n : ℤ) : ℝ) * (2 * π) by
            push_cast; ring, show 2 * π * (t - n) = 2 * π * t - (n : ℤ) * (2 * π) by ring,
          sin_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
        exact hz
      have := Real.injOn_sin ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
        ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩ hz'
      nlinarith [mul_left_cancel₀ two_pi_pos.ne' this]

/-- On a sixth round an integer the loop is vertical and its framing horizontal. -/
theorem kink_piece (m : ℤ) {t : ℝ} (n : ℤ) (h : |t - n| ≤ 1 / 6) :
    (kink m).angle t = n * (2 * π) ∧ deriv (kink m).angle t = 0 ∧
      (kink m).turn t =
        m * (2 * π) * smoothTransition ((3 * sin (2 * π * t) + 1) / 2) + (m * n : ℤ) * (2 * π) ∧
      0 < deriv (kink m).height t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hsin : sin (2 * π * (t - n)) = sin (2 * π * t) := by
    rw [show 2 * π * (t - n) = 2 * π * t - n * (2 * π) by ring, sin_sub_int_mul_two_pi]
  have hb : |sin (2 * π * t) / 16| ≤ 1 / 16 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (by norm_num)
  obtain ⟨b1, b2⟩ := abs_le.1 hb
  have hf : ∀ y : ℝ, |y - n| ≤ 1 / 4 → phase y = n := fun y hy => by
    rw [phase_eq n ⟨by linarith [(abs_le.1 hy).1], by linarith [(abs_le.1 hy).2]⟩,
      smoothTransition.zero_of_nonpos (by linarith [(abs_le.1 hy).2]), add_zero]
  have hkt : |kinkTime t - n| < 1 / 4 := abs_lt.2
    ⟨by simp only [kinkTime]; linarith, by simp only [kinkTime]; linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 2 * π * phase (kinkTime t) = _
    rw [hf _ hkt.le]; ring
  · have e : (kink m).angle =ᶠ[𝓝 t] fun _ => (n : ℝ) * (2 * π) := by
      filter_upwards [(isOpen_lt (contDiff_kinkTime.continuous.sub continuous_const).abs
        continuous_const).mem_nhds hkt] with y (hy : |kinkTime y - n| < 1 / 4)
      show 2 * π * phase (kinkTime y) = _
      rw [hf _ hy.le]; ring
    rw [e.deriv_eq, deriv_const]
  · show (m : ℝ) * (2 * π) * kinkShare t = _
    rw [kinkShare_eq n (h.trans (by norm_num)), kinkStep, if_pos (h.trans (by norm_num)), hsin]
    push_cast
    ring
  · show 0 < deriv (fun t => sin (2 * π * t)) t
    rw [show deriv (fun t => sin (2 * π * t)) t = cos (2 * π * t) * (2 * π) from
      (((hasDerivAt_id t).const_mul (2 * π)).congr_deriv (mul_one _)).sin.deriv,
      show cos (2 * π * t) = cos (2 * π * (t - n)) by
        rw [show 2 * π * (t - n) = 2 * π * t - n * (2 * π) by ring, cos_sub_int_mul_two_pi]]
    exact mul_pos (cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩) two_pi_pos

/-- Away from these pieces the loop misses the middle of the line over the point of angle zero. -/
theorem kink_piece_of_mem (m : ℤ) {t : ℝ} (h : |(kink m).height t| ≤ 2 / 3)
    (hc : cos ((kink m).angle t) = 1) : ∃ n : ℤ, |t - n| < 1 / 6 := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) * (2 * π) = 2 * π * phase (kinkTime t) :=
    (cos_eq_one_iff _).1 hc
  have hp : phase (kinkTime t) = phase ((k : ℝ)) := by
    rw [show phase (k : ℝ) = k by
      rw [phase_eq k ⟨by linarith, by linarith⟩, sub_self, smoothTransition.zero_of_nonpos
        (by norm_num), add_zero]]
    apply mul_left_cancel₀ two_pi_pos.ne'
    linarith
  obtain ⟨n, hn⟩ : ∃ n : ℤ, |t - n| < 1 / 4 := by
    rcases phase_inj hp with e | ⟨n, hn, -⟩
    · exact ⟨k, abs_lt_of_kinkTime (by rw [e, sub_self, abs_zero]; norm_num)⟩
    · exact ⟨n, abs_lt_of_kinkTime hn⟩
  refine ⟨n, ?_⟩
  by_contra! h'
  have hs : |sin (2 * π * t)| = sin (2 * π * |t - n|) := by
    have e : sin (2 * π * t) = sin (2 * π * (t - n)) := by
      rw [show 2 * π * (t - n) = 2 * π * t - n * (2 * π) by ring, sin_sub_int_mul_two_pi]
    rcases le_total 0 (t - n) with h0 | h0
    · rw [e, abs_of_nonneg h0, abs_of_nonneg]
      exact sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos, abs_lt.1 hn])
    · rw [e, abs_of_nonpos h0, mul_neg, sin_neg, abs_of_nonpos]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos])
        (by nlinarith [pi_pos, abs_lt.1 hn])
  have h3 : sin (π / 3) ≤ sin (2 * π * |t - n|) := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos]) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  rw [sin_pi_div_three, ← hs] at h3
  have : (4 : ℝ) / 3 < √3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  change |sin (2 * π * t)| ≤ _ at h
  linarith

end CylinderProfile

end Canon

end
