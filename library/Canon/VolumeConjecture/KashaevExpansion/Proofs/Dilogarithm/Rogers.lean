import Canon.Lemmas.ExtendedBloch.Reflection
import Mathlib.Analysis.Complex.Convex

/-!
# The principal Rogers dilogarithm off its cuts

Its derivative, its behaviour under conjugation, and Landen's identity for the dilogarithm.

## Main results

* `VolumeConjecture.Expansion.dilog_one_sub_inv`: `Li₂ (1 - 1/z) = -Li₂ (1 - z) - (log z)²/2` off
  the negative axis.
* `VolumeConjecture.Expansion.hasDerivAt_principal`
* `VolumeConjecture.Expansion.conj_principal`
* `VolumeConjecture.Expansion.principal_inv`,
  `VolumeConjecture.Expansion.principal_inv_of_im_pos`: inversion off the real axis.
-/

noncomputable section

open Set Complex RogersSheets
open scoped Real

namespace VolumeConjecture.Expansion

/-- Off the cut the dilogarithm commutes with conjugation. -/
theorem dilog_conj {z : ℂ} (hz : 1 - z ∈ slitPlane) :
    dilog (starRingEnd ℂ z) = starRingEnd ℂ (dilog z) := by
  simp only [dilog, map_neg, intervalIntegral.integral_of_le zero_le_one]
  rw [← integral_conj, neg_inj]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  simp only [map_div₀, conj_ofReal,
    ← log_conj _ (slitPlane_arg_ne_pi (one_sub_mul_mem_slitPlane hz (Ioc_subset_Icc_self ht))),
    map_sub, map_one, map_mul]

/-- The two sides of Landen's identity have the same derivative. -/
theorem hasDerivAt_dilog_landen {z : ℂ} (hz : z ∈ slitPlane) :
    HasDerivAt (fun w => dilog (1 - w⁻¹) + dilog (1 - w) + log w ^ 2 / 2) 0 z := by
  have hz0 := slitPlane_ne_zero hz
  have hi : 1 - (1 - z⁻¹) ∈ slitPlane := by
    rw [sub_sub_cancel, mem_slitPlane_iff_arg]
    refine ⟨?_, inv_ne_zero hz0⟩
    rw [arg_inv, if_neg (slitPlane_arg_ne_pi hz)]
    exact fun h => (neg_pi_lt_arg z).ne' (by linarith)
  have hs : 1 - (1 - z) ∈ slitPlane := by rwa [sub_sub_cancel]
  have h1 : HasDerivAt (fun w : ℂ => 1 - w⁻¹) ((z ^ 2)⁻¹) z := by
    simpa using (hasDerivAt_inv hz0).const_sub 1
  have h2 : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub 1
  have h3 : HasDerivAt (fun w : ℂ => log w ^ 2 / 2) (log z / z) z :=
    (((hasDerivAt_log hz).pow 2).div_const 2).congr_deriv (by push_cast; ring)
  rcases eq_or_ne z 1 with rfl | h1z
  · have d1 := (hasDerivAt_dilog_integral hi).comp (h := fun w : ℂ => 1 - w⁻¹) (1 : ℂ) h1
    have d2 := (hasDerivAt_dilog_integral hs).comp (h := fun w : ℂ => 1 - w) (1 : ℂ) h2
    refine ((d1.add d2).add h3).congr_deriv ?_
    simp
  have hd1 : 1 - z⁻¹ ≠ 0 := sub_ne_zero.2 fun h => h1z (inv_eq_one.1 h.symm)
  have hd2 : 1 - z ≠ 0 := sub_ne_zero.2 (Ne.symm h1z)
  have d1 := (hasDerivAt_dilog_of_one_sub_mem_slitPlane hd1 hi).comp
    (h := fun w : ℂ => 1 - w⁻¹) z h1
  have d2 := (hasDerivAt_dilog_of_one_sub_mem_slitPlane hd2 hs).comp
    (h := fun w : ℂ => 1 - w) z h2
  refine ((d1.add d2).add h3).congr_deriv ?_
  rw [sub_sub_cancel, sub_sub_cancel, log_inv _ (slitPlane_arg_ne_pi hz)]
  field_simp
  ring

/-- **Landen's identity.** -/
theorem dilog_one_sub_inv {z : ℂ} (hz : z ∈ slitPlane) :
    dilog (1 - z⁻¹) = -dilog (1 - z) - log z ^ 2 / 2 := by
  have hc : IsPreconnected slitPlane :=
    (starConvex_one_slitPlane.isPathConnected (by simp)).isConnected.isPreconnected
  have h := isOpen_slitPlane.is_const_of_deriv_eq_zero hc
    (fun w hw => (hasDerivAt_dilog_landen hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hasDerivAt_dilog_landen hw).deriv) hz one_mem_slitPlane
  have h0 : dilog 0 = 0 := by simp [dilog]
  simp only [inv_one, sub_self, h0, log_one, zero_pow two_ne_zero, zero_div, add_zero] at h
  linear_combination h

/-- The derivative of the principal Rogers dilogarithm off both cuts. -/
theorem hasDerivAt_principal {z : ℂ} (hz : z ∈ slitPlane) (hz' : 1 - z ∈ slitPlane) :
    HasDerivAt principal (-(log (1 - z) / z + log z / (1 - z)) / 2) z := by
  have h1 := slitPlane_ne_zero hz
  have h2 := slitPlane_ne_zero hz'
  have hl : HasDerivAt (fun w : ℂ => log (1 - w)) (-1 / (1 - z)) z :=
    ((hasDerivAt_id z).const_sub 1).clog hz'
  refine (((hasDerivAt_dilog_of_one_sub_mem_slitPlane h1 hz').add
    (((hasDerivAt_log hz).mul hl).div_const 2)).sub_const ((π : ℂ) ^ 2 / 6)).congr_deriv ?_
  field_simp
  ring

/-- The conjugate of a principal Rogers value off both cuts. -/
theorem conj_principal {z : ℂ} (hz : z ∈ slitPlane) (hz' : 1 - z ∈ slitPlane) :
    starRingEnd ℂ (principal z) = principal (starRingEnd ℂ z) := by
  simp only [principal, map_sub, map_add, map_div₀, map_mul, map_pow, map_ofNat, conj_ofReal,
    ← log_conj _ (slitPlane_arg_ne_pi hz), ← log_conj _ (slitPlane_arg_ne_pi hz'),
    ← dilog_conj hz', map_one]

/-- The inversion of the principal Rogers dilogarithm below the real axis. -/
theorem principal_inv {z : ℂ} (hz : z.im < 0) :
    principal z⁻¹ = -principal z - π * I / 2 * log z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hn : 0 < normSq z := normSq_pos.2 hz0
  have hs : z ∈ slitPlane := mem_slitPlane_iff.2 (.inr hz.ne)
  have hs1 : 1 - z ∈ slitPlane := mem_slitPlane_iff.2 (.inr (by simp; linarith))
  have hi : 0 < (z⁻¹).im := by rw [inv_im]; exact div_pos (by linarith) hn
  have hr := principal_add_principal_one_sub (z := z⁻¹) (mem_slitPlane_iff.2 (.inr hi.ne'))
    (mem_slitPlane_iff.2 (.inr (ne_of_lt
      (show (1 - z⁻¹).im < 0 by simp only [sub_im, one_im]; linarith))))
  have hr' := principal_add_principal_one_sub hs hs1
  have hlog : log (1 - z⁻¹) = log (1 - z) - π * I - log z := by
    have e : exp (log (1 - z) - π * I - log z) = 1 - z⁻¹ := by
      rw [exp_sub, exp_sub, exp_log (slitPlane_ne_zero hs1), exp_log hz0, exp_pi_mul_I]
      field_simp
      ring
    have h1 : 0 ≤ (1 - z).arg := arg_nonneg_iff.2 (by simp; linarith)
    have h2 : z.arg < 0 := arg_neg_iff.2 hz
    rw [← e, log_exp] <;> simp [log_im] <;>
      linarith [arg_le_pi (1 - z), neg_pi_lt_arg z, Real.pi_pos]
  simp only [principal, sub_sub_cancel, log_inv z (slitPlane_arg_ne_pi hs), hlog,
    dilog_one_sub_inv hs] at hr hr' ⊢
  linear_combination hr + hr'

/-- The two principal values at `z` and `1/z` above the real axis. -/
theorem principal_inv_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    principal z⁻¹ = -principal z + π * I / 2 * log z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h := principal_inv (z := z⁻¹) (by
    rw [inv_im]; exact div_neg_of_neg_of_pos (by linarith) (normSq_pos.2 hz0))
  rw [inv_inv, log_inv z (slitPlane_arg_ne_pi (mem_slitPlane_iff.2 (.inr hz.ne')))] at h
  linear_combination h

end VolumeConjecture.Expansion
