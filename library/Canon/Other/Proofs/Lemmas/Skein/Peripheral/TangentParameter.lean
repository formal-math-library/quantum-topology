import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Parameters of a circle which follows a line

A smooth loop around `i` with polar radius `ρ` runs along the real axis at the parameters of
modulus at most `a` and above it at the others. The parameter `slowParameter ε x` of the point `x`
of the axis is as small as desired, and is the value at the angle of `x` seen from `i` of a
change of parameter of degree one.
-/

noncomputable section

open Real Set Function
open scoped ContDiff

namespace Canon.Skein

/-- The parameter given to the point `x` of the axis: the tangent of the angle `π t`, with
`tan (2 π t) = x`, is shrunk by the factor `ε`. -/
def slowParameter (ε x : ℝ) : ℝ := arctan (ε * tan (arctan x / 2)) / π

lemma cos_arctan_div_two_pos (x : ℝ) : 0 < cos (arctan x / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith [neg_pi_div_two_lt_arctan x, pi_pos],
    by linarith [arctan_lt_pi_div_two x, pi_pos]⟩

lemma contDiff_slowParameter (ε : ℝ) : ContDiff ℝ ∞ (slowParameter ε) := by
  refine (contDiff_arctan.comp (contDiff_const.mul ?_)).div_const _
  rw [contDiff_iff_contDiffAt]
  exact fun x => ContDiffAt.comp (g := tan) (f := fun y => arctan y / 2) x
    (Real.contDiffAt_tan.2 (cos_arctan_div_two_pos x).ne')
    (contDiff_arctan.div_const 2).contDiffAt

lemma deriv_slowParameter_pos {ε : ℝ} (hε : 0 < ε) (x : ℝ) : 0 < deriv (slowParameter ε) x := by
  have h1 : HasDerivAt (fun y => arctan y / 2) (1 / (1 + x ^ 2) / 2) x :=
    (hasDerivAt_arctan x).div_const 2
  have h2 : HasDerivAt (fun y => tan (arctan y / 2)) _ x :=
    HasDerivAt.comp (h := fun y => arctan y / 2) x
      (Real.hasDerivAt_tan (cos_arctan_div_two_pos x).ne') h1
  have h : HasDerivAt (fun y => arctan (ε * tan (arctan y / 2)) / π) _ x :=
    ((h2.const_mul ε).arctan).div_const π
  rw [show slowParameter ε = fun y => arctan (ε * tan (arctan y / 2)) / π from rfl, h.deriv]
  have := cos_arctan_div_two_pos x
  positivity

lemma abs_slowParameter_lt {ε : ℝ} (hε : 0 < ε) (x : ℝ) : |slowParameter ε x| < ε := by
  have htan : |tan (arctan x / 2)| ≤ 1 := by
    rw [← tan_pi_div_four, abs_le, ← tan_neg]
    have h := Real.strictMonoOn_tan.monotoneOn
    have hm : arctan x / 2 ∈ Ioo (-(π / 2)) (π / 2) :=
      ⟨by linarith [neg_pi_div_two_lt_arctan x, pi_pos],
        by linarith [arctan_lt_pi_div_two x, pi_pos]⟩
    exact ⟨h ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hm
        (by linarith [neg_pi_div_two_lt_arctan x]),
      h hm ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
        (by linarith [arctan_lt_pi_div_two x])⟩
  have hle : ∀ y : ℝ, |arctan y| ≤ |y| := fun y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (C := 1) (f := arctan)
      (fun z _ => differentiable_arctan z) (fun z _ => ?_) convex_univ (mem_univ 0) (mem_univ y)
    · simpa using this
    · rw [Real.deriv_arctan, Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith [sq_nonneg z]
  rw [slowParameter, abs_div, abs_of_pos pi_pos, div_lt_iff₀ pi_pos]
  calc |arctan (ε * tan (arctan x / 2))| ≤ |ε * tan (arctan x / 2)| := hle _
    _ ≤ ε * 1 := by rw [abs_mul, abs_of_pos hε]; exact mul_le_mul_of_nonneg_left htan hε.le
    _ < ε * π := mul_lt_mul_of_pos_left (by linarith [Real.two_le_pi]) hε

/-- A change of parameter of degree one which is `slowParameter ε` of the tangent of the angle at
the parameters of modulus less than a quarter. -/
theorem exists_isParameterChange_slowParameter {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ κ : ℝ → ℝ, SimpleClosedCurve.IsParameterChange κ ∧
      (∀ t, κ (t + 1) = κ t + 1) ∧
      ∀ t, |t| < 1 / 4 → κ t = slowParameter ε (tan (2 * π * t)) := by
  have hden : ∀ y, 0 < cos y ^ 2 + ε * sin y ^ 2 := fun y => by
    nlinarith [sin_sq_add_cos_sq y, mul_nonneg (sub_nonneg.2 hε1) (sq_nonneg (cos y))]
  let κ : ℝ → ℝ := fun t => t -
    arctan ((1 - ε) * (sin (π * t) * cos (π * t)) / (cos (π * t) ^ 2 + ε * sin (π * t) ^ 2)) / π
  have hlin : ContDiff ℝ ∞ fun t : ℝ => π * t := contDiff_const.mul contDiff_id
  have hsm : ContDiff ℝ ∞ κ := contDiff_id.sub ((contDiff_arctan.comp
    ((contDiff_const.mul ((contDiff_sin.comp hlin).mul (contDiff_cos.comp hlin))).div
      (((contDiff_cos.comp hlin).pow 2).add (contDiff_const.mul ((contDiff_sin.comp hlin).pow 2)))
      fun t => (hden _).ne')).div_const π)
  have hshift : ∀ t, κ (t + 1) = κ t + 1 := fun t => by
    simp only [κ, mul_add, mul_one, sin_add_pi, cos_add_pi, neg_mul_neg, neg_sq]
    ring
  refine ⟨κ, ⟨hsm, fun t => ?_, 1, .inl rfl, fun t => by simpa using hshift t⟩, hshift,
    fun t ht => ?_⟩
  · have hd : HasDerivAt (fun s : ℝ => π * s) π t := by
      simpa using (hasDerivAt_id t).const_mul π
    have h : HasDerivAt κ _ t := (hasDerivAt_id t).sub
      (((((hd.sin).mul hd.cos).const_mul (1 - ε)).div
        ((hd.cos.fun_pow 2).add ((hd.sin.fun_pow 2).const_mul ε)) (hden _).ne').arctan.div_const π)
    rw [h.deriv]
    have hne : 0 < cos (π * t) ^ 2 + ε ^ 2 * sin (π * t) ^ 2 := by
      nlinarith [sin_sq_add_cos_sq (π * t),
        mul_nonneg (mul_nonneg (sub_nonneg.2 hε1) (by linarith : (0:ℝ) ≤ 1 + ε))
          (sq_nonneg (cos (π * t)))]
    refine ne_of_eq_of_ne (b := ε / (cos (π * t) ^ 2 + ε ^ 2 * sin (π * t) ^ 2)) ?_
      (div_pos hε hne).ne'
    have := (hden (π * t)).ne'
    have hq : (cos (π * t) ^ 2 + ε * sin (π * t) ^ 2) ^ 2 +
        ((1 - ε) * (sin (π * t) * cos (π * t))) ^ 2 =
        cos (π * t) ^ 2 + ε ^ 2 * sin (π * t) ^ 2 := by
      linear_combination (cos (π * t) ^ 2 + ε ^ 2 * sin (π * t) ^ 2) * sin_sq_add_cos_sq (π * t)
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, div_pow, Pi.mul_apply, Pi.add_apply,
      Pi.div_apply]
    field_simp
    rw [← sub_eq_zero]
    ring_nf
    rw [show cos (π * t) ^ 6 = (cos (π * t) ^ 2) ^ 3 by ring,
      show cos (π * t) ^ 4 = (cos (π * t) ^ 2) ^ 2 by ring, cos_sq' (π * t)]
    ring
  · have hπt : π * t ∈ Ioo (-(π / 4)) (π / 4) := by
      rw [abs_lt] at ht
      constructor <;> nlinarith [pi_pos]
    have hat : arctan (tan (2 * π * t)) / 2 = π * t := by
      rw [arctan_tan (by linarith [hπt.1]) (by linarith [hπt.2])]
      ring
    have hc : 0 < cos (π * t) :=
      cos_pos_of_mem_Ioo ⟨by linarith [hπt.1, pi_pos], by linarith [hπt.2, pi_pos]⟩
    have hadd : arctan (tan (π * t)) + arctan (-(ε * tan (π * t))) =
        arctan ((tan (π * t) + -(ε * tan (π * t))) / (1 - tan (π * t) * -(ε * tan (π * t)))) :=
      arctan_add (by nlinarith [mul_self_nonneg (tan (π * t))])
    rw [arctan_neg, arctan_tan (by linarith [hπt.1, pi_pos]) (by linarith [hπt.2, pi_pos])] at hadd
    simp only [κ, slowParameter, hat]
    rw [show (1 - ε) * (sin (π * t) * cos (π * t)) / (cos (π * t) ^ 2 + ε * sin (π * t) ^ 2) =
        (tan (π * t) + -(ε * tan (π * t))) / (1 - tan (π * t) * -(ε * tan (π * t))) by
      rw [tan_eq_sin_div_cos, show 1 - sin (π * t) / cos (π * t) *
        -(ε * (sin (π * t) / cos (π * t))) =
        (cos (π * t) ^ 2 + ε * sin (π * t) ^ 2) / cos (π * t) ^ 2 by field_simp; ring]
      field_simp
      ring, ← hadd]
    field_simp
    ring

/-- The polar radius of a loop around `i` which runs along the real axis at the parameters of
modulus at most `a` and above it at the others. -/
theorem exists_tangentRadius : ∃ (ρ : ℝ → ℝ) (a : ℝ), 0 < a ∧ a < 1 / 4 ∧ ContDiff ℝ ∞ ρ ∧
    Periodic ρ 1 ∧ (∀ t, 1 / 2 ≤ ρ t) ∧
    (∀ t ∈ Icc (-a) a, ρ t * cos (2 * π * t) = 1) ∧
    ∀ t ∈ Ioo a (1 - a), ρ t * cos (2 * π * t) < 1 := by
  set b : ℝ → ℝ := fun c => smoothTransition (4 * (c - 1 / 2)) with hb
  set B : ℝ → ℝ := fun c =>
    b c / (c + 2 * (1 - smoothTransition (4 * (c - 1 / 4)))) + (1 - b c) / 2 with hB
  have hb0 : ∀ c ≤ (1 / 2 : ℝ), b c = 0 := fun c hc =>
    smoothTransition.zero_of_nonpos (by linarith)
  have hb1 : ∀ c, (3 / 4 : ℝ) ≤ c → b c = 1 := fun c hc =>
    smoothTransition.one_of_one_le (by linarith)
  have hblt : ∀ c < (3 / 4 : ℝ), b c < 1 := fun c hc =>
    smoothTransition.lt_one_of_lt_one (by linarith)
  have hBlow : ∀ c ≤ (1 / 2 : ℝ), B c = 1 / 2 := fun c hc => by simp [hB, hb0 c hc]
  have hBhigh : ∀ c, (1 / 2 : ℝ) ≤ c → B c = b c / c + (1 - b c) / 2 := fun c hc => by
    simp only [hB]
    rw [smoothTransition.one_of_one_le (show 1 ≤ 4 * (c - 1 / 4) by linarith)]
    simp
  have hbI : ∀ c, 0 ≤ b c ∧ b c ≤ 1 := fun c =>
    ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  set a := arccos (3 / 4) / (2 * π) with ha
  have hcos : cos (2 * π * a) = 3 / 4 := by
    rw [ha, mul_div_cancel₀ _ (by positivity), cos_arccos (by norm_num) (by norm_num)]
  have ha0 : 0 < a := div_pos (arccos_pos.2 (by norm_num)) (by positivity)
  have ha4 : a < 1 / 4 := by
    rw [ha, div_lt_iff₀ (by positivity)]
    linarith [arccos_lt_pi_div_two.2 (by norm_num : (0 : ℝ) < 3 / 4)]
  have hlin : ContDiff ℝ ∞ fun t : ℝ => cos (2 * π * t) :=
    contDiff_cos.comp (contDiff_const.mul contDiff_id)
  refine ⟨fun t => B (cos (2 * π * t)), a, ha0, ha4, ?_, fun t => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · rw [show (fun t => B (cos (2 * π * t))) = fun t => b (cos (2 * π * t)) /
        (cos (2 * π * t) + 2 * (1 - smoothTransition (4 * (cos (2 * π * t) - 1 / 4)))) +
          (1 - b (cos (2 * π * t))) / 2 from funext fun t => by simp [hB]]
    have hbs : ContDiff ℝ ∞ fun t => b (cos (2 * π * t)) :=
      smoothTransition.contDiff.comp (contDiff_const.mul (hlin.sub contDiff_const))
    refine (hbs.div (hlin.add (contDiff_const.mul (contDiff_const.sub
      (smoothTransition.contDiff.comp (contDiff_const.mul (hlin.sub contDiff_const))))))
      fun t => ?_).add ((contDiff_const.sub hbs).div_const 2)
    show cos (2 * π * t) + 2 * (1 - smoothTransition (4 * (cos (2 * π * t) - 1 / 4))) ≠ 0
    rcases le_or_gt (cos (2 * π * t)) (1 / 4) with h | h
    · rw [smoothTransition.zero_of_nonpos (by linarith)]
      linarith [neg_one_le_cos (2 * π * t)]
    · linarith [smoothTransition.le_one (4 * (cos (2 * π * t) - 1 / 4))]
  · simp only [mul_add, mul_one, cos_add_two_pi]
  · set c := cos (2 * π * t) with hc
    rcases le_total c (1 / 2) with h | h
    · exact (hBlow c h).ge
    · show 1 / 2 ≤ B c
      rw [hBhigh c h]
      have h1 : b c ≤ b c / c :=
        le_div_self (hbI c).1 (by linarith) (cos_le_one _)
      linarith [(hbI c).1]
  · have hc : 3 / 4 ≤ cos (2 * π * t) := by
      rw [← hcos, ← cos_abs (2 * π * t)]
      refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by nlinarith [pi_pos]) ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (by positivity)
    show B (cos (2 * π * t)) * cos (2 * π * t) = 1
    rw [hBhigh _ (by linarith), hb1 _ hc, sub_self, zero_div, add_zero,
      one_div_mul_cancel (by linarith : cos (2 * π * t) ≠ 0)]
  · have hc : cos (2 * π * t) < 3 / 4 := by
      rw [← hcos]
      rcases le_or_gt (2 * π * t) π with h | h
      · exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) h
          (by nlinarith [ht.1, pi_pos])
      · rw [← cos_two_pi_sub (2 * π * t)]
        exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
          (by nlinarith [ht.2, pi_pos])
    show B (cos (2 * π * t)) * cos (2 * π * t) < 1
    rcases le_or_gt (cos (2 * π * t)) (1 / 2) with h | h
    · rw [hBlow _ h]; linarith
    · rw [hBhigh _ h.le, add_mul, div_mul_cancel₀ _ (by linarith : cos (2 * π * t) ≠ 0)]
      have := mul_lt_mul_of_pos_left hc (sub_pos.2 (hblt _ hc))
      nlinarith

end Canon.Skein

end
