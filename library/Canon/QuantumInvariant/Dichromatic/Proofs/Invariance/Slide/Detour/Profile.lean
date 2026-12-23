import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Smooth clipping

The function `v ↦ v · exp (-1/v)` for positive `v`, extended by zero, is smooth, grows slower than
the identity and stays within one of it.  Subtracted beyond two thresholds it clips the identity
to a bounded interval, smoothly and strictly monotonically.

## Main definitions

* `HandleCalculus.Detour.ramp`: the function `v · exp (-1/v)`.
* `HandleCalculus.Detour.clip`: the identity clipped outside `|u| ≤ m`.
-/

noncomputable section

open Set Filter
open scoped ContDiff Topology

namespace HandleCalculus.Detour

/-- The product of `v` with `exp (-1/v)`, zero for `v ≤ 0`. -/
def ramp (v : ℝ) : ℝ := v * expNegInvGlue v

/-- The ramp is smooth. -/
theorem contDiff_ramp : ContDiff ℝ ∞ ramp := contDiff_id.mul expNegInvGlue.contDiff

/-- The ramp vanishes on the negative axis. -/
theorem ramp_of_nonpos {v : ℝ} (h : v ≤ 0) : ramp v = 0 := by
  simp [ramp, expNegInvGlue.zero_of_nonpos h]

/-- The ramp is nowhere negative. -/
theorem ramp_nonneg (v : ℝ) : 0 ≤ ramp v := by
  rcases le_total v 0 with h | h
  · rw [ramp_of_nonpos h]
  · exact mul_nonneg h (expNegInvGlue.nonneg v)

/-- The ramp stays within one of the identity. -/
theorem sub_ramp_le (v : ℝ) : v - ramp v ≤ 1 := by
  rcases le_or_gt v 0 with h | h
  · rw [ramp_of_nonpos h]
    linarith
  · have e := Real.add_one_le_exp (-v⁻¹)
    have : ramp v = v * Real.exp (-v⁻¹) := by simp [ramp, expNegInvGlue, not_le.2 h]
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left e h.le, mul_inv_cancel₀ h.ne']

/-- The ramp lies below the positive part. -/
theorem ramp_le (v : ℝ) : ramp v ≤ max v 0 := by
  rcases le_or_gt v 0 with h | h
  · rw [ramp_of_nonpos h]
    exact le_max_right _ _
  · refine le_trans ?_ (le_max_left _ _)
    have : ramp v = v * Real.exp (-v⁻¹) := by simp [ramp, expNegInvGlue, not_le.2 h]
    rw [this]
    exact mul_le_of_le_one_right h.le (Real.exp_le_one_iff.2 (by simp [h.le]))

/-- The ramp is flat on the closed negative axis. -/
theorem deriv_ramp_of_nonpos {v : ℝ} (h : v ≤ 0) : deriv ramp v = 0 := by
  rcases h.eq_or_lt with rfl | h
  · have hd := (hasDerivAt_id' (0 : ℝ)).fun_mul
      ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) 0).hasDerivAt
    show deriv (fun x : ℝ => x * expNegInvGlue x) 0 = 0
    rw [hd.deriv]
    simp
  · rw [(eventuallyEq_of_mem (Iio_mem_nhds h) fun x hx => ramp_of_nonpos (le_of_lt hx) :
      ramp =ᶠ[𝓝 v] fun _ => 0).deriv_eq]
    simp

/-- The slope of the ramp is less than one. -/
theorem deriv_ramp_lt_one (v : ℝ) : deriv ramp v < 1 := by
  rcases le_or_gt v 0 with h | h
  · rw [deriv_ramp_of_nonpos h]
    exact one_pos
  · have e : ramp =ᶠ[𝓝 v] fun x => x * Real.exp (-x⁻¹) :=
      eventuallyEq_of_mem (Ioi_mem_nhds h) fun x hx => by simp [ramp, expNegInvGlue, not_le.2 hx.out]
    have hd : HasDerivAt (fun x : ℝ => x * Real.exp (-x⁻¹))
        (1 * Real.exp (-v⁻¹) + v * (Real.exp (-v⁻¹) * -(-(v ^ 2)⁻¹))) v :=
      (hasDerivAt_id' v).fun_mul ((hasDerivAt_inv h.ne').neg.exp)
    rw [e.deriv_eq, hd.deriv]
    have hx : 0 < v⁻¹ := inv_pos.2 h
    have h1 : 1 + v⁻¹ < Real.exp v⁻¹ := by linarith [Real.add_one_lt_exp hx.ne']
    calc 1 * Real.exp (-v⁻¹) + v * (Real.exp (-v⁻¹) * -(-(v ^ 2)⁻¹))
        = (1 + v⁻¹) * Real.exp (-v⁻¹) := by field_simp
      _ < Real.exp v⁻¹ * Real.exp (-v⁻¹) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]

/-- The identity clipped smoothly outside `|u| ≤ m`, to the accuracy `s`. -/
def clip (m s u : ℝ) : ℝ := u - s * ramp ((u - m) / s) + s * ramp ((-u - m) / s)

/-- Clipping is smooth. -/
theorem contDiff_clip (m s : ℝ) : ContDiff ℝ ∞ (clip m s) :=
  (contDiff_id.sub (contDiff_const.mul (contDiff_ramp.comp
    ((contDiff_id.sub contDiff_const).div_const s)))).add
      (contDiff_const.mul (contDiff_ramp.comp
        ((contDiff_id.neg.sub contDiff_const).div_const s)))

/-- Inside the thresholds nothing is changed. -/
theorem clip_of_abs_le {m s u : ℝ} (hs : 0 < s) (h : |u| ≤ m) : clip m s u = u := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [clip, ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le),
    ramp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)]
  simp

/-- Clipping has positive slope. -/
theorem deriv_clip_pos {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) (u : ℝ) : 0 < deriv (clip m s) u := by
  have hr := fun v => ((contDiff_ramp.differentiable (by simp)) v).hasDerivAt
  have h1 := (hr ((u - m) / s)).comp u (((hasDerivAt_id' u).sub_const m).div_const s)
  have h2 := (hr ((-u - m) / s)).comp u (((hasDerivAt_id' u).fun_neg.sub_const m).div_const s)
  have h := ((hasDerivAt_id' u).fun_sub (h1.const_mul s)).fun_add (h2.const_mul s)
  rw [show clip m s = _ from rfl, HasDerivAt.deriv (f := clip m s) h]
  field_simp
  -- at most one of the two ramps moves
  rcases le_or_gt u m with hu | hu
  · rw [deriv_ramp_of_nonpos (v := (u - m) / s)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)]
    linarith [deriv_ramp_lt_one ((-u - m) / s)]
  · rw [deriv_ramp_of_nonpos (v := (-u - m) / s)
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)]
    linarith [deriv_ramp_lt_one ((u - m) / s)]

/-- Clipping is strictly monotone. -/
theorem strictMono_clip {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) : StrictMono (clip m s) :=
  strictMono_of_deriv_pos (deriv_clip_pos hm hs)

/-- Clipped values are bounded by the threshold and the accuracy. -/
theorem abs_clip_le {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s) (u : ℝ) : |clip m s u| ≤ m + s := by
  have key : ∀ u, clip m s u ≤ m + s := fun u => by
    rcases le_or_gt u m with hu | hu
    · calc clip m s u ≤ clip m s m := (strictMono_clip hm hs).monotone hu
        _ = m := clip_of_abs_le hs (abs_le.2 ⟨by linarith, le_rfl⟩)
        _ ≤ m + s := by linarith
    · rw [clip, ramp_of_nonpos (v := (-u - m) / s)
        (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)]
      have := mul_le_mul_of_nonneg_left (sub_ramp_le ((u - m) / s)) hs.le
      rw [mul_sub, mul_div_cancel₀ _ hs.ne', mul_one] at this
      linarith
  have hodd : clip m s (-u) = -clip m s u := by simp [clip]; ring
  exact abs_le.2 ⟨by linarith [key (-u)], key u⟩

end HandleCalculus.Detour

end
