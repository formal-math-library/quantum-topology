/-
Radial piecewise linear squeezes.
-/
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Kinks

The kink with the parameters `a`, `b`, `R` is the radial map of a normed space which is the
homothety by `b / a` on the ball of radius `a`, the identity outside the ball of radius `R` and
linear in the radius in between.  It takes the ball of radius `a` to that of radius `b`.

## Main definitions

* `BordismPresentation.ModularFunctor.kink a b R`.

## Main results

* `BordismPresentation.ModularFunctor.kink_kink`: exchanging `a` and `b` gives the inverse.
-/

open Set Function

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The weight of the homothety at the radius `r`: one up to `a`, zero from `R` on. -/
def kinkCut (a R r : ℝ) : ℝ :=
  min 1 (a * max 0 (R - r) / ((R - a) * max r a))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The kink.** -/
def kink (a b R : ℝ) (u : E) : E :=
  (1 + (b / a - 1) * kinkCut a R ‖u‖) • u

variable {a b R : ℝ}

theorem kinkCut_of_le (ha : 0 < a) (haR : a < R) {r : ℝ} (hr : r ≤ a) : kinkCut a R r = 1 := by
  rw [kinkCut, max_eq_right hr, max_eq_right (by linarith), min_eq_left]
  rw [le_div_iff₀ (mul_pos (sub_pos.2 haR) ha), one_mul, mul_comm a]
  exact mul_le_mul_of_nonneg_right (by linarith) ha.le

theorem kinkCut_of_ge (ha : 0 < a) (haR : a < R) {r : ℝ} (hr : a ≤ r) (hrR : r ≤ R) :
    kinkCut a R r = a * (R - r) / ((R - a) * r) := by
  rw [kinkCut, max_eq_left hr, max_eq_right (by linarith), min_eq_right]
  rw [div_le_one (mul_pos (sub_pos.2 haR) (ha.trans_le hr))]
  nlinarith [mul_nonneg (sub_nonneg.2 hr) (ha.trans haR).le]

theorem kinkCut_of_end {r : ℝ} (hr : R ≤ r) : kinkCut a R r = 0 := by
  rw [kinkCut, max_eq_left (by linarith), mul_zero, zero_div, min_eq_right zero_le_one]

theorem kink_of_le (ha : 0 < a) (haR : a < R) {u : E} (hu : ‖u‖ ≤ a) :
    kink a b R u = (b / a) • u := by
  rw [kink, kinkCut_of_le ha haR hu, mul_one, add_sub_cancel]

theorem kink_of_ge {u : E} (hu : R ≤ ‖u‖) : kink a b R u = u := by
  rw [kink, kinkCut_of_end hu, mul_zero, add_zero, one_smul]

theorem kink_self (ha : a ≠ 0) (u : E) : kink a a R u = u := by
  rw [kink, div_self ha, sub_self, zero_mul, add_zero, one_smul]

/-- In between the radius moves linearly. -/
theorem kinkFactor_mul (ha : 0 < a) (haR : a < R) {r : ℝ} (hr : a ≤ r) (hrR : r ≤ R) :
    (1 + (b / a - 1) * kinkCut a R r) * r = r + (b - a) * (R - r) / (R - a) := by
  rw [kinkCut_of_ge ha haR hr hrR]
  have := (ha.trans_le hr).ne'
  have := (sub_pos.2 haR).ne'
  field_simp

/-- The factor is positive. -/
theorem kinkFactor_pos (ha : 0 < a) (hb : 0 < b) (haR : a < R) (r : ℝ) :
    0 < 1 + (b / a - 1) * kinkCut a R r := by
  have h1 : kinkCut a R r ≤ 1 := min_le_left _ _
  have h0 : 0 ≤ kinkCut a R r := le_min zero_le_one (div_nonneg
    (mul_nonneg ha.le (le_max_left _ _))
    (mul_nonneg (sub_pos.2 haR).le (ha.le.trans (le_max_right _ _))))
  rcases h0.eq_or_lt with h | h
  · rw [← h, mul_zero, add_zero]
    exact one_pos
  · nlinarith [mul_pos (div_pos hb ha) h]

/-- The radius of the image. -/
theorem norm_kink (ha : 0 < a) (hb : 0 < b) (haR : a < R) (u : E) :
    ‖kink a b R u‖ =
      if ‖u‖ ≤ a then b / a * ‖u‖
      else if ‖u‖ ≤ R then ‖u‖ + (b - a) * (R - ‖u‖) / (R - a) else ‖u‖ := by
  rw [kink, norm_smul, Real.norm_of_nonneg (kinkFactor_pos ha hb haR _).le]
  split_ifs with h h'
  · rw [kinkCut_of_le ha haR h, mul_one, add_sub_cancel]
  · exact kinkFactor_mul ha haR (le_of_not_ge h) h'
  · rw [kinkCut_of_end (le_of_not_ge h'), mul_zero, add_zero, one_mul]

/-- Between the radii `a` and `R` the image lies between `b` and `R`. -/
theorem norm_kink_mem (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) {u : E}
    (h₁ : a ≤ ‖u‖) (h₂ : ‖u‖ ≤ R) : b ≤ ‖kink a b R u‖ ∧ ‖kink a b R u‖ ≤ R := by
  have hn : ‖kink a b R u‖ = ‖u‖ + (b - a) * (R - ‖u‖) / (R - a) := by
    rw [kink, norm_smul, Real.norm_of_nonneg (kinkFactor_pos ha hb haR _).le]
    exact kinkFactor_mul ha haR h₁ h₂
  have hd := sub_pos.2 haR
  have e : ‖u‖ + (b - a) * (R - ‖u‖) / (R - a) =
      b + (R - b) * (‖u‖ - a) / (R - a) := by
    field_simp
    ring
  have e' : ‖u‖ + (b - a) * (R - ‖u‖) / (R - a) =
      R - (R - b) * (R - ‖u‖) / (R - a) := by
    field_simp
    ring
  constructor
  · rw [hn, e]
    have : 0 ≤ (R - b) * (‖u‖ - a) / (R - a) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
    linarith
  · rw [hn, e']
    have : 0 ≤ (R - b) * (R - ‖u‖) / (R - a) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hd.le
    linarith

/-- **Exchanging `a` and `b` gives the inverse.** -/
theorem kink_kink (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) (u : E) :
    kink b a R (kink a b R u) = u := by
  rcases le_total ‖u‖ a with h | h
  · have hn : ‖(b / a) • u‖ ≤ b := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hb ha).le, div_mul_eq_mul_div, div_le_iff₀ ha]
      exact mul_le_mul_of_nonneg_left h hb.le
    rw [kink_of_le ha haR h, kink_of_le hb hbR hn, smul_smul,
      div_mul_div_cancel₀ hb.ne', div_self ha.ne', one_smul]
  rcases le_total R ‖u‖ with h' | h'
  · rw [kink_of_ge h', kink_of_ge h']
  obtain ⟨hlo, hhi⟩ := norm_kink_mem ha hb haR hbR h h'
  have hr : 0 < ‖u‖ := ha.trans_le h
  set f := 1 + (b / a - 1) * kinkCut a R ‖u‖ with hf
  have hfu : kink a b R u = f • u := rfl
  have hn : ‖f • u‖ = f * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (kinkFactor_pos ha hb haR _).le]
  rw [hfu, hn] at hlo hhi
  have hg := kinkFactor_mul (b := a) hb hbR hlo hhi
  have hF := kinkFactor_mul (b := b) ha haR h h'
  rw [hfu, kink, hn, smul_smul]
  refine Eq.trans (congrArg (· • u) (mul_right_cancel₀ hr.ne' ?_)) (one_smul ℝ u)
  rw [mul_assoc, hg, hf, hF, one_mul]
  have := (sub_pos.2 haR).ne'
  have := (sub_pos.2 hbR).ne'
  field_simp
  ring

theorem bijective_kink (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) :
    Bijective (kink a b R : E → E) :=
  bijective_iff_has_inverse.2 ⟨kink b a R, kink_kink ha hb haR hbR, kink_kink hb ha hbR haR⟩

/-- The ball of radius `R` is kept. -/
theorem norm_kink_le_iff (ha : 0 < a) (hb : 0 < b) (haR : a < R) (hbR : b < R) (u : E) :
    ‖kink a b R u‖ ≤ R ↔ ‖u‖ ≤ R := by
  constructor
  · intro h
    by_contra h'
    rw [kink_of_ge (le_of_not_ge h')] at h
    exact h' h
  · intro h
    rcases le_total ‖u‖ a with hu | hu
    · rw [norm_kink ha hb haR, if_pos hu, div_mul_eq_mul_div, div_le_iff₀ ha]
      calc b * ‖u‖ ≤ b * a := mul_le_mul_of_nonneg_left hu hb.le
        _ ≤ R * a := mul_le_mul_of_nonneg_right hbR.le ha.le
    · exact (norm_kink_mem ha hb haR hbR hu h).2

/-- Kinks are continuous in the parameters and the point. -/
theorem _root_.Continuous.kink {X : Type*} [TopologicalSpace X] {A B : X → ℝ} {u : X → E}
    (hA : Continuous A) (hB : Continuous B) (hu : Continuous u) (hA0 : ∀ x, 0 < A x)
    (hAR : ∀ x, A x < R) : Continuous fun x => kink (A x) (B x) R (u x) := by
  refine Continuous.smul (continuous_const.add (((hB.div hA fun x => (hA0 x).ne').sub
    continuous_const).mul ?_)) hu
  exact continuous_const.min ((hA.mul (continuous_const.max (continuous_const.sub hu.norm))).div
    ((continuous_const.sub hA).mul (hu.norm.max hA)) fun x => mul_ne_zero (sub_pos.2 (hAR x)).ne'
      ((hA0 x).trans_le (le_max_right _ _)).ne')

end BordismPresentation.ModularFunctor

end
