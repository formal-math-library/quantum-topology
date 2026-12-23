import Canon.Other.Proofs.Lemmas.Skein.Heights
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The height of a knot with one drop

A periodic height in `(0, 1)` that falls strictly on `(-s/4, s/4)` and rises strictly on the rest
of the period.
-/

noncomputable section

open Set Real
open scoped Manifold ContDiff

namespace Canon.Skein

/-- The real height with one drop. -/
def oneDropProfile (s t : ℝ) : ℝ :=
  1 / 2 - 1 / 4 * (√(1 - cos (π * s / 2) ^ 2) * sin (2 * π * t) /
    (1 - cos (π * s / 2) * cos (2 * π * t)))

/-- The height with one drop is within a quarter of one half. -/
lemma abs_oneDropProfile_sub_le (s t : ℝ) : |oneDropProfile s t - 1 / 2| ≤ 1 / 4 := by
  set a := cos (π * s / 2)
  set x := 2 * π * t
  have ha : a ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_cos_le_one _)
  have hsq : (√(1 - a ^ 2) * sin x) ^ 2 ≤ (1 - a * cos x) ^ 2 := by
    rw [mul_pow, sq_sqrt (by linarith), Real.sin_sq]
    nlinarith [sq_nonneg (cos x - a)]
  have h : |√(1 - a ^ 2) * sin x / (1 - a * cos x)| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ (sq_le_sq.1 hsq) (abs_nonneg _)
  simp only [oneDropProfile]
  rw [show ∀ y : ℝ, 1 / 2 - 1 / 4 * y - 1 / 2 = -(1 / 4 * y) from fun y => by ring, abs_neg,
    abs_mul]
  norm_num at h ⊢
  linarith

/-- The height with one drop, as a point of the open interval. -/
def oneDropHeight (s t : ℝ) : openUnitInterval :=
  ⟨oneDropProfile s t, by
    obtain ⟨h₁, h₂⟩ := abs_le.1 (abs_oneDropProfile_sub_le s t)
    constructor <;> linarith⟩

/-- The height with one drop has period one. -/
lemma periodic_oneDropHeight (s : ℝ) : Function.Periodic (oneDropHeight s) 1 := fun t => by
  refine Subtype.ext ?_
  show oneDropProfile s (t + 1) = oneDropProfile s t
  rw [oneDropProfile, oneDropProfile, mul_add, mul_one, sin_add_two_pi, cos_add_two_pi]

variable {s : ℝ}

/-- The denominator of the height with one drop is positive. -/
lemma one_sub_cos_mul_pos (hs₀ : 0 < s) (hs₁ : s < 1) (t : ℝ) :
    0 < 1 - cos (π * s / 2) * cos (2 * π * t) := by
  have h₀ : 0 < cos (π * s / 2) :=
    cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have h₁ : cos (π * s / 2) < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by nlinarith [pi_pos]) (by positivity)
  nlinarith [cos_le_one (2 * π * t)]

/-- The height with one drop is smooth. -/
lemma contDiff_oneDropProfile (hs₀ : 0 < s) (hs₁ : s < 1) : ContDiff ℝ ∞ (oneDropProfile s) :=
  contDiff_const.sub (contDiff_const.mul ((contDiff_const.mul
    (contDiff_sin.comp (contDiff_const.mul contDiff_id))).div
    (contDiff_const.sub (contDiff_const.mul (contDiff_cos.comp (contDiff_const.mul contDiff_id))))
    fun t => (one_sub_cos_mul_pos hs₀ hs₁ t).ne'))

/-- The height with one drop is smooth, as a map into the interval. -/
lemma contMDiff_oneDropHeight (hs₀ : 0 < s) (hs₁ : s < 1) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (oneDropHeight s) :=
  contMDiff_iff_val.2 (contDiff_oneDropProfile hs₀ hs₁).contMDiff

/-- The slope of the height with one drop. -/
lemma deriv_oneDropProfile (hs₀ : 0 < s) (hs₁ : s < 1) (t : ℝ) :
    deriv (oneDropProfile s) t = π / 2 * √(1 - cos (π * s / 2) ^ 2) *
      (cos (π * s / 2) - cos (2 * π * t)) /
        (1 - cos (π * s / 2) * cos (2 * π * t)) ^ 2 := by
  set a := cos (π * s / 2)
  have hd := (one_sub_cos_mul_pos hs₀ hs₁ t).ne'
  have hx : HasDerivAt (fun u => 2 * π * u) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  refine (((hx.sin.const_mul √(1 - a ^ 2)).div ((hx.cos.const_mul a).const_sub 1)
    hd).const_mul (1 / 4)).const_sub (1 / 2) |>.deriv.trans ?_
  field_simp
  rw [← neg_div]
  congr 1
  rw [Real.sin_sq]
  ring

/-- The sign of the slope is that of `cos (π s / 2) - cos (2 π t)`. -/
lemma deriv_oneDropProfile_pos_iff (hs₀ : 0 < s) (hs₁ : s < 1) (t : ℝ) :
    (0 < deriv (oneDropProfile s) t ↔ cos (2 * π * t) < cos (π * s / 2)) ∧
      (deriv (oneDropProfile s) t < 0 ↔ cos (π * s / 2) < cos (2 * π * t)) := by
  have hd := one_sub_cos_mul_pos hs₀ hs₁ t
  have hq : 0 < √(1 - cos (π * s / 2) ^ 2) := by
    rw [← Real.sin_sq, sqrt_sq_eq_abs]
    exact abs_pos.2 (sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])).ne'
  have hc : 0 < π / 2 * √(1 - cos (π * s / 2) ^ 2) /
      (1 - cos (π * s / 2) * cos (2 * π * t)) ^ 2 := by positivity
  rw [deriv_oneDropProfile hs₀ hs₁, mul_div_right_comm, mul_pos_iff_of_pos_left hc,
    mul_neg_iff, sub_pos, sub_neg]
  exact ⟨Iff.rfl, ⟨fun h => (h.resolve_right fun h => lt_asymm hc h.1).2, fun h => .inl ⟨hc, h⟩⟩⟩

/-- The height rises outside the drop. -/
lemma deriv_oneDropProfile_pos (hs₀ : 0 < s) (hs₁ : s < 1) {t : ℝ}
    (ht : t ∈ Ioo (s / 4) (1 - s / 4)) : 0 < deriv (oneDropProfile s) t := by
  refine (deriv_oneDropProfile_pos_iff hs₀ hs₁ t).1.2 ?_
  rcases le_total t (1 / 2) with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos, ht.1])
  · rw [← cos_two_pi_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos])
      (by nlinarith [pi_pos, ht.2])

/-- The height increases from the end of the drop to its start one period later. -/
lemma strictMonoOn_oneDropHeight (hs₀ : 0 < s) (hs₁ : s < 1) :
    StrictMonoOn (oneDropHeight s) (Icc (s / 4) (1 - s / 4)) := fun _ ha _ hb h =>
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (contDiff_oneDropProfile hs₀ hs₁).continuous.continuousOn
    (fun t ht => deriv_oneDropProfile_pos hs₀ hs₁ (by rwa [interior_Icc] at ht)) ha hb h

end Canon.Skein
