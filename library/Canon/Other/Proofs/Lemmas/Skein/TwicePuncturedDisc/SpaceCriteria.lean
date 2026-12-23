import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceLink
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Criteria for curves in space coordinates to be framed knots

Elementary conditions for a velocity and a framing vector to be independent, and for two
parameters to give the same point of a curve written in the cosine and sine of `2πt`.
-/

noncomputable section

open Real Set

namespace Canon.Skein.TwicePuncturedDisc

/-- Parameters with the same cosine and sine of `2πt` differ by an integer. -/
lemma exists_int_of_cos_sin {s t : ℝ} (hc : cos (2 * π * s) = cos (2 * π * t))
    (hs : sin (2 * π * s) = sin (2 * π * t)) : ∃ k : ℤ, t = s + k := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj hc.symm hs.symm)
  exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linarith)⟩

lemma cos_two_pi_mul_add_one (t : ℝ) : cos (2 * π * (t + 1)) = cos (2 * π * t) := by
  rw [mul_add, mul_one, cos_add_two_pi]

lemma sin_two_pi_mul_add_one (t : ℝ) : sin (2 * π * (t + 1)) = sin (2 * π * t) := by
  rw [mul_add, mul_one, sin_add_two_pi]

lemma hasDerivAt_cos_two_pi_mul (t : ℝ) :
    HasDerivAt (fun t => cos (2 * π * t)) (-(2 * π) * sin (2 * π * t)) t := by
  have h := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at h
  exact h.cos.congr_deriv (by simp only [id_eq]; ring)

lemma hasDerivAt_sin_two_pi_mul (t : ℝ) :
    HasDerivAt (fun t => sin (2 * π * t)) (2 * π * cos (2 * π * t)) t := by
  have h := (hasDerivAt_id t).const_mul (2 * π)
  rw [mul_one] at h
  exact h.sin.congr_deriv (by simp only [id_eq]; ring)

/-- A framing that turns the horizontal velocity, or is vertical, is independent of it. -/
lemma independent_of_cross {V F : (ℝ × ℝ) × ℝ} (hV : V.1 ≠ 0)
    (hF : V.1.1 * F.1.2 - V.1.2 * F.1.1 ≠ 0 ∨ (F.1 = 0 ∧ F.2 ≠ 0)) :
    LinearIndependent ℝ ![V, F] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  obtain ⟨⟨⟨v₁, v₂⟩, v₃⟩, ⟨⟨f₁, f₂⟩, f₃⟩⟩ := V, F
  simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero] at hab hF hV
  obtain ⟨⟨h1, h2⟩, h3⟩ := hab
  rcases hF with hF | ⟨⟨rfl, rfl⟩, hf⟩
  · refine ⟨(mul_eq_zero.1 (show a * (v₁ * f₂ - v₂ * f₁) = 0 by
      linear_combination f₂ * h1 - f₁ * h2)).resolve_right hF,
      (mul_eq_zero.1 (show b * (v₁ * f₂ - v₂ * f₁) = 0 by
      linear_combination v₁ * h2 - v₂ * h1)).resolve_right hF⟩
  · have ha : a = 0 := by
      by_contra ha
      simp only [mul_zero, add_zero] at h1 h2
      exact hV (Prod.ext ((mul_eq_zero.1 h1).resolve_left ha) ((mul_eq_zero.1 h2).resolve_left ha))
    subst ha
    exact ⟨rfl, (mul_eq_zero.1 (show b * f₃ = 0 by linarith)).resolve_right hf⟩

/-- A framing not orthogonal to a vector orthogonal to the velocity is independent of it. -/
lemma independent_of_dot {V F N : (ℝ × ℝ) × ℝ} (hV : V ≠ 0)
    (hN : V.1.1 * N.1.1 + V.1.2 * N.1.2 + V.2 * N.2 = 0)
    (hF : F.1.1 * N.1.1 + F.1.2 * N.1.2 + F.2 * N.2 ≠ 0) : LinearIndependent ℝ ![V, F] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1 * N.1.1 + p.1.2 * N.1.2 + p.2 * N.2) hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero, zero_mul, add_zero] at h1
  have hb : b = 0 := (mul_eq_zero.1 (show b * (F.1.1 * N.1.1 + F.1.2 * N.1.2 + F.2 * N.2) = 0 by
    linear_combination h1 - a * hN)).resolve_right hF
  subst hb
  rw [zero_smul, add_zero, smul_eq_zero] at hab
  exact ⟨hab.resolve_right hV, rfl⟩

/-- A radial framing is independent of a velocity that turns about the axis. -/
lemma independent_of_radial {V F : (ℝ × ℝ) × ℝ} {p : ℝ × ℝ} {k : ℝ}
    (hV : p.1 * V.1.2 - p.2 * V.1.1 ≠ 0) (hF : F.1 = k • p) (hne : F ≠ 0) :
    LinearIndependent ℝ ![V, F] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have h1 := congrArg (fun q : (ℝ × ℝ) × ℝ => p.1 * q.1.2 - p.2 * q.1.1) hab
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_zero,
    Prod.snd_zero, mul_zero, sub_zero] at h1
  have hF1 : F.1.1 = k * p.1 := by rw [hF]; rfl
  have hF2 : F.1.2 = k * p.2 := by rw [hF]; rfl
  rw [hF1, hF2] at h1
  have ha : a = 0 := (mul_eq_zero.1 (show a * (p.1 * V.1.2 - p.2 * V.1.1) = 0 by
    linear_combination h1)).resolve_right hV
  subst ha
  rw [zero_smul, zero_add, smul_eq_zero] at hab
  exact ⟨rfl, hab.resolve_right hne⟩

end Canon.Skein.TwicePuncturedDisc

end
