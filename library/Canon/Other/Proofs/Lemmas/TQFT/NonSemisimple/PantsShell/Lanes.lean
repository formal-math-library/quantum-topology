import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Inversion
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsSlice
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lanes and heights in the plane of the shell

The change of coordinates carries the part of the upper half of the shell outside one circle onto
the slice of the round pants, and a point at a lane below `23/10` and a height between those of
the spheres lies there. The curves of the net given by lanes and heights are smooth, with the
derivative read off from theirs.

## Main results

* `Canon.PantsShell.ofShellSlice_mem_slice`, `Canon.PantsShell.mem_slice_of_lane`
* `Canon.PantsShell.planePos_inj`, `Canon.PantsShell.hasDerivAt_planePos`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff ComplexConjugate

namespace Canon.PantsShell

theorem sqrt_three_mem : √(3 : ℝ) ∈ Ioo (1732 / 1000 : ℝ) (17321 / 10000) :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num),
    (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)⟩

theorem sphereHeight_mem : sphereHeight ∈ Ioo (11 / 10 : ℝ) 2 := by
  obtain ⟨h₁, h₂⟩ := sqrt_three_mem
  constructor
  · rw [sphereHeight, Real.lt_log_iff_exp_lt (by positivity),
      show (11 / 10 : ℝ) = 1 + 1 / 10 by norm_num, Real.exp_add]
    have h : Real.exp (1 / 10) ≤ 1 / (1 - 1 / 10) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1, Real.exp_pos (1 / 10)]
  · rw [sphereHeight, Real.log_lt_iff_lt_exp (by positivity), show (2 : ℝ) = 1 + 1 by norm_num,
      Real.exp_add]
    nlinarith [Real.exp_one_gt_d9]

/-! ### The slice -/

theorem ofShellSlice_im (η : ℂ) :
    (ofShellSlice η).im = 2 * √3 * η.im / normSq (η + 1) := by
  simp [ofShellSlice, div_im]
  ring

theorem im_ofShellSlice_pos {η : ℂ} (h : 0 < η.im) : 0 < (ofShellSlice η).im := by
  have : η + 1 ≠ 0 := fun e ↦ h.ne' (by simpa using congrArg Complex.im e)
  rw [ofShellSlice_im]
  exact div_pos (by positivity) (normSq_pos.2 this)

theorem ne_neg_one_of_im_pos {η : ℂ} (h : 0 < η.im) : η ≠ -1 := fun e ↦ by simp [e] at h

/-- The three spheres in the plane of the shell. -/
theorem normSq_ofShellSlice {η : ℂ} (h : η ≠ -1) :
    (16 - normSq (ofShellSlice η)) * normSq (η + 1) = 13 * normSq η + 38 * η.re + 13 ∧
    (normSq (ofShellSlice η + 2) - 1) * normSq (η + 1) =
      (6 + 4 * √3) * (normSq η - (7 - 4 * √3)) ∧
    (normSq (ofShellSlice η - 2) - 1) * normSq (η + 1) =
      (4 * √3 - 6) * (7 + 4 * √3 - normSq η) := by
  have hd : η + 1 ≠ 0 := fun e ↦ h (eq_neg_of_add_eq_zero_left e)
  have e : ofShellSlice η * (η + 1) = √3 * (η - 1) := div_mul_cancel₀ _ hd
  have hs := sqrt_three_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_mul, ← normSq_mul, e]
    simp [normSq_apply]
    linear_combination (-((η.re - 1) ^ 2 + η.im ^ 2)) * hs
  · rw [sub_mul, ← normSq_mul, add_mul, e]
    simp [normSq_apply]
    linear_combination ((η.re - 1) ^ 2 + η.im ^ 2 - 16) * hs
  · rw [sub_mul, ← normSq_mul, sub_mul, e]
    simp [normSq_apply]
    linear_combination ((η.re - 1) ^ 2 + η.im ^ 2 - 16) * hs

/-- The part of the shell that the coordinates carry into the slice. -/
theorem ofShellSlice_mem_slice {η : ℂ} (h₀ : 0 < η.im)
    (h₁ : normSq η ∈ Ioo (7 - 4 * √3) (7 + 4 * √3))
    (h₂ : 0 < 13 * normSq η + 38 * η.re + 13) : ofShellSlice η ∈ RoundPants.slice := by
  obtain ⟨ea, eb, ec⟩ := normSq_ofShellSlice (ne_neg_one_of_im_pos h₀)
  have hd : 0 < normSq (η + 1) :=
    normSq_pos.2 fun e ↦ h₀.ne' (by simpa using congrArg Complex.im e)
  have h3 := sqrt_three_mem.1
  have a : 0 < 16 - normSq (ofShellSlice η) := by nlinarith
  have b : 0 < normSq (ofShellSlice η + 2) - 1 := by nlinarith [h₁.1]
  have c : 0 < normSq (ofShellSlice η - 2) - 1 := by nlinarith [h₁.2]
  simp only [← Complex.sq_norm] at a b c
  refine RoundPants.mem_slice.2 ⟨im_ofShellSlice_pos h₀, ?_, ?_, ?_⟩ <;>
    nlinarith [norm_nonneg (ofShellSlice η), norm_nonneg (ofShellSlice η + 2),
      norm_nonneg (ofShellSlice η - 2)]

/-- The slice is symmetric. -/
theorem neg_conj_mem_slice {q : ℂ} (h : q ∈ RoundPants.slice) : -conj q ∈ RoundPants.slice := by
  obtain ⟨h0, h1, h2, h3⟩ := RoundPants.mem_slice.1 h
  have e : ∀ c : ℝ, ‖-conj q + c‖ = ‖q - c‖ := fun c ↦ by
    rw [← norm_neg, neg_add_rev, neg_neg, ← Complex.norm_conj]
    simp [sub_eq_neg_add]
  refine RoundPants.mem_slice.2 ⟨by simpa using h0, by simpa using h1, ?_, ?_⟩
  · simpa using h3.trans_eq (e 2).symm
  · have := e (-2)
    push_cast at this
    simpa [sub_eq_add_neg] using h2.trans_eq (by simpa [sub_eq_add_neg] using this.symm)

/-! ### Lanes and heights -/

theorem planePos_re (u w : ℝ) :
    (planePos u w).re = Real.exp w * (1 - u ^ 2) / (1 + u ^ 2) := by
  have : (0 : ℝ) < 1 + u ^ 2 := by positivity
  simp [planePos, laneDirection, div_re, normSq_apply, Complex.exp_ofReal_re]
  field_simp
  ring

theorem planePos_im (u w : ℝ) : (planePos u w).im = Real.exp w * (2 * u) / (1 + u ^ 2) := by
  have : (0 : ℝ) < 1 + u ^ 2 := by positivity
  simp [planePos, laneDirection, div_im, normSq_apply, Complex.exp_ofReal_re]
  field_simp
  ring

theorem normSq_planePos (u w : ℝ) : normSq (planePos u w) = Real.exp w ^ 2 := by
  have : (0 : ℝ) < 1 + u ^ 2 := by positivity
  rw [normSq_apply, planePos_re, planePos_im]
  field_simp
  ring

theorem planePos_ne_zero (u w : ℝ) : planePos u w ≠ 0 :=
  normSq_pos.1 (by rw [normSq_planePos]; positivity)

theorem im_planePos_pos {u : ℝ} (h : 0 < u) (w : ℝ) : 0 < (planePos u w).im := by
  rw [planePos_im]
  positivity

theorem planePos_inj {u u' w w' : ℝ} (hu : 0 < u) (hu' : 0 < u') :
    planePos u w = planePos u' w' ↔ u = u' ∧ w = w' := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h.1, h.2]⟩
  have hn := congrArg normSq h
  rw [normSq_planePos, normSq_planePos, sq_eq_sq₀ (Real.exp_pos w).le (Real.exp_pos w').le,
    Real.exp_eq_exp] at hn
  subst hn
  have hr := congrArg re h
  rw [planePos_re, planePos_re, mul_div_assoc, mul_div_assoc] at hr
  have he := mul_left_cancel₀ (Real.exp_pos w).ne' hr
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  exact ⟨(sq_eq_sq₀ hu.le hu'.le).1 (by linarith), rfl⟩

/-- The lanes below `23/10` lie in the slice between the two small spheres. -/
theorem mem_slice_of_lane {u w : ℝ} (hu : u ∈ Ioo (0 : ℝ) (23 / 10))
    (hw : w ∈ Ioo (-sphereHeight) sphereHeight) :
    ofShellSlice (planePos u w) ∈ RoundPants.slice := by
  have h0 : Real.exp (-sphereHeight) < Real.exp w := Real.exp_lt_exp.2 hw.1
  have h1 : Real.exp w < Real.exp sphereHeight := Real.exp_lt_exp.2 hw.2
  rw [exp_sphereHeight] at h1
  rw [exp_neg_sphereHeight] at h0
  have hs := sqrt_three_sq
  have := sqrt_three_mem.2
  refine ofShellSlice_mem_slice (im_planePos_pos hu.1 w) ⟨?_, ?_⟩ ?_ <;> rw [normSq_planePos]
  · nlinarith
  · nlinarith
  · rw [planePos_re]
    have h2 : (0 : ℝ) < 1 + u ^ 2 := by positivity
    set e := Real.exp w
    have he : 0 < e := Real.exp_pos w
    have h3 : u ^ 2 < 529 / 100 := by nlinarith [hu.1, hu.2]
    rw [show 13 * e ^ 2 + 38 * (e * (1 - u ^ 2) / (1 + u ^ 2)) + 13 =
      (13 * (e - 1) ^ 2 * (1 + u ^ 2) + e * (64 - 12 * u ^ 2)) / (1 + u ^ 2) by field_simp; ring]
    refine div_pos ?_ h2
    nlinarith [mul_nonneg (sq_nonneg (e - 1)) h2.le,
      mul_pos he (show 0 < 64 - 12 * u ^ 2 by linarith)]

theorem contDiff_planePos {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ fun x ↦ planePos (u x) (w x) := by
  have hc : ∀ {f : E → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun x ↦ (f x : ℂ) := fun hf ↦
    Complex.ofRealCLM.contDiff.comp hf
  refine (hc (Real.contDiff_exp.comp hw)).mul ((contDiff_const.add ((hc hu).mul contDiff_const)).mul
    ((contDiff_const.sub ((hc hu).mul contDiff_const)).inv fun x ↦ one_sub_mul_I_ne_zero (u x)))

theorem hasDerivAt_planePos {u w : ℝ → ℝ} {u' w' t : ℝ} (hu : HasDerivAt u u' t)
    (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s ↦ planePos (u s) (w s))
      ((w' + u' * (2 * I / (1 + u t ^ 2))) * planePos (u t) (w t)) t := by
  have hne := one_sub_mul_I_ne_zero (u t)
  have hl := (((hu.ofReal_comp).mul_const I).const_add (1 : ℂ)).div
    (((hu.ofReal_comp).mul_const I).const_sub (1 : ℂ)) hne
  refine ((hw.exp.ofReal_comp).mul hl).congr_deriv ?_
  have h2 : (1 : ℂ) + (u t : ℂ) ^ 2 = (1 - u t * I) * (1 + u t * I) := by
    linear_combination ((u t : ℂ) ^ 2) * I_sq
  have hne' : (1 : ℂ) + u t * I ≠ 0 := fun e ↦ by simpa using congrArg re e
  simp only [planePos, laneDirection, Pi.div_apply, ofReal_mul]
  rw [h2]
  field_simp
  ring

/-- Reading in space multiplies velocities in the shell by the derivative of the coordinates. -/
theorem hasDerivAt_ofShellSlice_comp {g : ℝ → ℂ} {d : ℂ} {t : ℝ} (hg : HasDerivAt g d t)
    (h : 0 < (g t).im) :
    HasDerivAt (fun s ↦ ofShellSlice (g s)) (2 * √3 / (g t + 1) ^ 2 * d) t :=
  (hasDerivAt_ofShellSlice (ne_neg_one_of_im_pos h)).comp t hg

theorem contDiff_ofShellSlice_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℂ} (hg : ContDiff ℝ ∞ g) (h : ∀ x, 0 < (g x).im) :
    ContDiff ℝ ∞ fun x ↦ ofShellSlice (g x) :=
  ((contDiff_const.mul (hg.sub contDiff_const)).mul
    ((hg.add contDiff_const).inv fun x e ↦ (h x).ne' (by simpa using congrArg Complex.im e)))

theorem injOn_ofShellSlice : InjOn ofShellSlice {η | 0 < η.im} := fun a ha b hb h ↦ by
  rw [← toShellSlice_ofShellSlice (ne_neg_one_of_im_pos ha), h,
    toShellSlice_ofShellSlice (ne_neg_one_of_im_pos hb)]

end Canon.PantsShell

end
