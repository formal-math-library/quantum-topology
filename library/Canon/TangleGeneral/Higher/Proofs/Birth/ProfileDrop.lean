import Canon.TangleGeneral.Higher.Proofs.Birth.StraightProfile

/-!
# The drop of a profile at its critical points

A profile with an inflection and a slope `c` there which is not positive lies below the parabola
with this slope and the second derivative at a step `h` after the inflection, up to this step.  So
it drops to its critical point after the inflection at least by a rational function of `c`, `h` and
this second derivative, and rises likewise to the one before.

## Main results

* `TangleGeneral.Higher.IsInflectedProfile.sq_le_drop`, `sq_le_rise`: **the drop and the rise.**
-/

open Set

noncomputable section

namespace TangleGeneral.Higher.IsInflectedProfile

variable {μ : ℝ → ℝ} {x₀ h : ℝ} (hμ : IsInflectedProfile μ x₀)
include hμ

/-- Up to a step after the inflection the profile is below a parabola. -/
theorem le_parabola {t : ℝ} (ht : t ∈ Icc 0 h) :
    μ (x₀ + t) ≤ μ x₀ + deriv μ x₀ * t + deriv (deriv μ) (x₀ + h) * t ^ 2 / 2 := by
  set A := deriv (deriv μ) (x₀ + h)
  set c := deriv μ x₀
  have hh : 0 ≤ h := ht.1.trans ht.2
  have hd : Differentiable ℝ μ := hμ.contDiff.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv μ) := hμ.contDiff_deriv.differentiable two_ne_zero
  have hbound : ∀ X ∈ Icc x₀ (x₀ + h), deriv μ X - c ≤ A * (X - x₀) := fun X hX ↦
    (convex_Icc x₀ (x₀ + h)).image_sub_le_mul_sub_of_deriv_le hd'.continuous.continuousOn
      hd'.differentiableOn (fun Y hY ↦ by
        rw [interior_Icc] at hY
        exact hμ.strictMono_deriv_deriv.monotone hY.2.le)
      _ (left_mem_Icc.2 (by linarith)) _ hX hX.1
  have hf : ∀ X, HasDerivAt (fun X ↦ μ X - (c * (X - x₀) + A * (X - x₀) ^ 2 / 2))
      (deriv μ X - (c + A * (X - x₀))) X := fun X ↦ by
    refine ((hd X).hasDerivAt.fun_sub ((((hasDerivAt_id' X).sub_const x₀).const_mul c).fun_add
      (((((hasDerivAt_id' X).sub_const x₀).fun_pow 2).const_mul A).div_const 2))).congr_deriv ?_
    simp
    ring
  have hle := antitoneOn_of_deriv_nonpos (convex_Icc x₀ (x₀ + h))
    (fun X _ ↦ (hf X).continuousAt.continuousWithinAt)
    (fun X _ ↦ (hf X).differentiableAt.differentiableWithinAt) (fun X hX ↦ by
      rw [interior_Icc] at hX
      rw [(hf X).deriv]
      linarith [hbound X (Ioo_subset_Icc_self hX)])
    (left_mem_Icc.2 (by linarith)) ⟨le_add_of_nonneg_right ht.1, by linarith [ht.2]⟩
    (le_add_of_nonneg_right ht.1)
  simp only [sub_self, add_sub_cancel_left, mul_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero] at hle
  linarith

/-- **A profile drops at least so much** to its critical point after the inflection. -/
theorem sq_le_drop (hc : deriv μ x₀ ≤ 0) (hh : 0 < h) {b : ℝ} (hb : x₀ ≤ b)
    (hd : deriv μ b = 0) :
    deriv μ x₀ ^ 2 * h ≤
      (μ x₀ - μ b) * (2 * (deriv (deriv μ) (x₀ + h) * h - deriv μ x₀)) := by
  set A := deriv (deriv μ) (x₀ + h)
  set c := deriv μ x₀
  have hA : 0 < A :=
    hμ.inflection.symm.trans_lt (hμ.strictMono_deriv_deriv (lt_add_of_pos_right x₀ hh))
  have hD : 0 < A * h - c := by nlinarith
  set t := -c * h / (A * h - c) with htdef
  have ht : t ∈ Icc 0 h := ⟨div_nonneg (mul_nonneg (neg_nonneg.2 hc) hh.le) hD.le,
    (div_le_iff₀ hD).2 (by nlinarith [mul_pos hA (mul_pos hh hh)])⟩
  have hb' := (hμ.le_of_critical hb hd (le_add_of_nonneg_right ht.1)).trans (hμ.le_parabola ht)
  have he : t * (A * h - c) = -c * h := div_mul_cancel₀ _ hD.ne'
  have hAt : A * t ≤ -c :=
    le_of_mul_le_mul_right (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.1 hc]) hh
  have hdrop : t * -c / 2 ≤ μ x₀ - μ b := by nlinarith [mul_le_mul_of_nonneg_left hAt ht.1]
  calc c ^ 2 * h = t * -c / 2 * (2 * (A * h - c)) := by rw [← neg_sq c]; linear_combination c * he
    _ ≤ (μ x₀ - μ b) * (2 * (A * h - c)) := mul_le_mul_of_nonneg_right hdrop (by linarith)

/-- **And rises at least so much** from that before it. -/
theorem sq_le_rise (hc : deriv μ x₀ ≤ 0) (hh : 0 < h) {a : ℝ} (ha : a ≤ x₀)
    (hd : deriv μ a = 0) :
    deriv μ x₀ ^ 2 * h ≤
      (μ a - μ x₀) * (2 * (-deriv (deriv μ) (x₀ - h) * h - deriv μ x₀)) := by
  obtain ⟨hm, he⟩ := hμ.mirror
  have e₂ : deriv (deriv fun X ↦ -μ (-X)) (-x₀ + h) = -deriv (deriv μ) (x₀ - h) := by
    rw [show deriv (fun X ↦ -μ (-X)) = fun X ↦ deriv μ (-X) from funext he, deriv_comp_neg,
      show -(-x₀ + h) = x₀ - h by ring]
  have h₂ := hm.sq_le_drop (by rwa [he, neg_neg]) hh (neg_le_neg ha) (by rw [he, neg_neg, hd])
  simp only [he, e₂, neg_neg] at h₂
  linarith

end TangleGeneral.Higher.IsInflectedProfile
