import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# A bend from the identity to two constant ends

A smooth odd function of one variable that is the identity near zero and is `1/2` and `-1/2` from
`1/2` and `-1/2` outwards.  It is the horizontal coordinate of a minimum whose ends are exactly
vertical.

## Main definitions

* `TangleGeneral.DimensionOne.bend`

## Main results

* `TangleGeneral.DimensionOne.bend_of_half_le`, `deriv_bend_eq_zero`: the ends are constant.
* `TangleGeneral.DimensionOne.deriv_bend_eq_one`: near zero it is the identity.
* `TangleGeneral.DimensionOne.clamp_eq`: a parameter is recovered from the bend and its absolute
  value.
-/

open Real Topology Filter
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The weight of the constant ends in the bend. -/
def bendWeight (τ : ℝ) : ℝ :=
  smoothTransition (8 * τ ^ 2 - 1)

/-- The radicand in the bend is positive. -/
theorem bend_radicand_pos (τ : ℝ) : 0 < τ ^ 2 + (1 - bendWeight τ) := by
  rcases eq_or_ne τ 0 with rfl | h
  · simp [bendWeight, smoothTransition.zero_of_nonpos]
  · have := smoothTransition.le_one (8 * τ ^ 2 - 1)
    have : 0 < τ ^ 2 := by positivity
    simp only [bendWeight]
    linarith

/-- The factor of the bend. -/
def bendFactor (τ : ℝ) : ℝ :=
  (1 - bendWeight τ) + bendWeight τ / (2 * √(τ ^ 2 + (1 - bendWeight τ)))

/-- The bend. -/
def bend (τ : ℝ) : ℝ :=
  τ * bendFactor τ

/-- The bend is smooth. -/
theorem contDiff_bend : ContDiff ℝ ∞ bend := by
  have hw : ContDiff ℝ ∞ bendWeight :=
    smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)
  refine contDiff_id.mul ((contDiff_const.sub hw).add (hw.div (contDiff_const.mul
    (((contDiff_id.pow 2).add (contDiff_const.sub hw)).sqrt fun τ ↦ (bend_radicand_pos τ).ne'))
      fun τ ↦ ?_))
  exact mul_ne_zero two_ne_zero (sqrt_ne_zero'.2 (bend_radicand_pos τ))

/-- The bend is odd. -/
theorem bend_neg (τ : ℝ) : bend (-τ) = -bend τ := by
  simp [bend, bendFactor, bendWeight]

/-- The factor is positive. -/
theorem bendFactor_pos (τ : ℝ) : 0 < bendFactor τ := by
  have h₁ : 0 ≤ bendWeight τ := smoothTransition.nonneg _
  have h₂ : bendWeight τ ≤ 1 := smoothTransition.le_one _
  have h₃ := sqrt_pos.2 (bend_radicand_pos τ)
  rcases h₁.eq_or_lt with h | h
  · simp [bendFactor, ← h]
  · exact add_pos_of_nonneg_of_pos (by linarith) (by positivity)

/-- Near zero the bend is the identity. -/
theorem bend_eq_self {τ : ℝ} (h : 8 * τ ^ 2 ≤ 1) : bend τ = τ := by
  simp [bend, bendFactor, bendWeight, smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]

/-- The upper end is constant. -/
theorem bend_of_half_le {τ : ℝ} (h : 1 / 2 ≤ τ) : bend τ = 1 / 2 := by
  have h1 : bendWeight τ = 1 := smoothTransition.one_of_one_le (by nlinarith)
  rw [bend, bendFactor, h1, sub_self, zero_add, add_zero, sqrt_sq (by linarith)]
  field_simp

/-- The lower end is constant. -/
theorem bend_of_le_neg_half {τ : ℝ} (h : τ ≤ -(1 / 2)) : bend τ = -(1 / 2) := by
  rw [← neg_neg τ, bend_neg, bend_of_half_le (by linarith)]

/-- Near zero the derivative of the bend is one. -/
theorem deriv_bend_eq_one {τ : ℝ} (h : 8 * τ ^ 2 < 1) : deriv bend τ = 1 := by
  have e : bend =ᶠ[𝓝 τ] id :=
    Filter.mem_of_superset ((isOpen_lt (continuous_const.mul (continuous_id.pow 2))
      continuous_const).mem_nhds h) fun x hx ↦ bend_eq_self (le_of_lt hx)
  rw [e.deriv_eq, deriv_id]

/-- On the ends the derivative of the bend vanishes. -/
theorem deriv_bend_eq_zero {τ : ℝ} (h : 1 / 2 ≤ |τ|) : deriv bend τ = 0 := by
  have hc : IsClosed {x | deriv bend x = 0} :=
    isClosed_eq (contDiff_bend.continuous_deriv (by simp)) continuous_const
  rcases le_abs'.1 h with h | h
  · refine (closure_minimal (fun x (hx : x < -(1 / 2)) ↦ ?_) hc :
      closure (Set.Iio (-(1 / 2) : ℝ)) ⊆ _) (by rw [closure_Iio]; exact h)
    have e : bend =ᶠ[𝓝 x] fun _ ↦ -(1 / 2) :=
      Filter.mem_of_superset (Iio_mem_nhds hx) fun y hy ↦ bend_of_le_neg_half (le_of_lt hy)
    change deriv bend x = 0
    rw [e.deriv_eq, deriv_const]
  · refine (closure_minimal (fun x (hx : 1 / 2 < x) ↦ ?_) hc :
      closure (Set.Ioi (1 / 2 : ℝ)) ⊆ _) (by rw [closure_Ioi]; exact h)
    have e : bend =ᶠ[𝓝 x] fun _ ↦ 1 / 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) fun y hy ↦ bend_of_half_le (le_of_lt hy)
    change deriv bend x = 0
    rw [e.deriv_eq, deriv_const]

/-- The bend of a nonnegative parameter is nonnegative, at most a half, and at least a third of
the parameter up to a half. -/
theorem bend_bounds {τ : ℝ} (h : 0 ≤ τ) :
    0 ≤ bend τ ∧ bend τ ≤ 1 / 2 ∧ (τ ≤ 1 / 2 → τ ≤ 3 * bend τ) := by
  refine ⟨mul_nonneg h (bendFactor_pos τ).le, ?_, fun hτ ↦ ?_⟩
  · rcases le_total (1 / 2) τ with h' | h'
    · rw [bend_of_half_le h']
    · have h₁ : 0 ≤ bendWeight τ := smoothTransition.nonneg _
      have h₂ : bendWeight τ ≤ 1 := smoothTransition.le_one _
      have hs := sqrt_pos.2 (bend_radicand_pos τ)
      have hle : τ ≤ √(τ ^ 2 + (1 - bendWeight τ)) :=
        le_sqrt_of_sq_le (by linarith)
      have h4 :
          τ * (bendWeight τ / (2 * √(τ ^ 2 + (1 - bendWeight τ)))) ≤ bendWeight τ / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith
      rw [bend, bendFactor, mul_add]
      nlinarith
  · have h₁ : 0 ≤ bendWeight τ := smoothTransition.nonneg _
    have h₂ : bendWeight τ ≤ 1 := smoothTransition.le_one _
    have hs := sqrt_pos.2 (bend_radicand_pos τ)
    have hle : √(τ ^ 2 + (1 - bendWeight τ)) ≤ 3 / 2 :=
      sqrt_le_iff.2 ⟨by norm_num, by nlinarith⟩
    have h4 : bendWeight τ / 3 ≤ bendWeight τ / (2 * √(τ ^ 2 + (1 - bendWeight τ))) :=
      div_le_div_of_nonneg_left h₁ (by positivity) (by linarith)
    have h5 : 1 / 3 ≤ bendFactor τ := by
      simp only [bendFactor]
      linarith
    have := mul_le_mul_of_nonneg_left h5 h
    simp only [bend]
    linarith

/-- The bend stays within a half. -/
theorem abs_bend_le (τ : ℝ) : |bend τ| ≤ 1 / 2 := by
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg (bend_bounds h).1]
    exact (bend_bounds h).2.1
  · have := bend_bounds (neg_nonneg.2 h)
    rw [bend_neg] at this
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- A parameter is recovered from its absolute value and its bend. -/
theorem clamp_eq (τ : ℝ) : max (-|τ|) (min |τ| (3 * bend τ * (1 + 2 * |τ|))) = τ := by
  have key : ∀ x : ℝ, 0 ≤ x → x ≤ 3 * bend x * (1 + 2 * x) := fun x hx ↦ by
    obtain ⟨h₁, -, h₂⟩ := bend_bounds hx
    rcases le_total x (1 / 2) with h | h
    · nlinarith [h₂ h, mul_nonneg h₁ hx]
    · rw [bend_of_half_le h]
      linarith
  rcases le_total 0 τ with h | h
  · rw [abs_of_nonneg h, min_eq_left (key τ h), max_eq_right (by linarith)]
  · have hk := key (-τ) (neg_nonneg.2 h)
    rw [bend_neg] at hk
    rw [abs_of_nonpos h, neg_neg, min_eq_right (by linarith), max_eq_left (by linarith)]

end TangleGeneral.DimensionOne
