import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum.Bend

/-!
# The horizontal coordinates of a zigzag and of its births

The zigzag runs horizontally by half the sum of the bends about its two extrema.  Its births
cross the middle by a smooth increasing ramp between the same two constant ends.

## Main definitions

* `TangleGeneral.DimensionOne.zigAcross`: the horizontal coordinate of the zigzag.
* `TangleGeneral.DimensionOne.birthAcross`: that of its births.

## Main results

* `TangleGeneral.DimensionOne.deriv_birthAcross_pos`: the ramp rises strictly inside.
* `TangleGeneral.DimensionOne.zigAcross_lt`, `abs_zigAcross_lt`, `lt_zigAcross`: the three
  branches of the zigzag lie apart.
-/

open Real Set
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The smooth step has positive slope inside the unit interval. -/
theorem deriv_smoothTransition_pos {x : ℝ} (h₀ : 0 < x) (h₁ : x < 1) :
    0 < deriv smoothTransition x := by
  have hg : ∀ y : ℝ, HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := fun y ↦ by
    simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
  have h2 : HasDerivAt (fun y : ℝ ↦ expNegInvGlue (1 - y))
      ((1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * (-1)) x :=
    (hg (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
  have hp := expNegInvGlue.pos_of_pos h₀
  have hq := expNegInvGlue.pos_of_pos (sub_pos.2 h₁)
  have hd : HasDerivAt smoothTransition _ x :=
    (hg x).div ((hg x).add h2) (smoothTransition.pos_denom x).ne'
  rw [hd.deriv]
  refine div_pos ?_ (pow_pos (smoothTransition.pos_denom x) 2)
  have e₁ : 0 < x⁻¹ ^ 2 * expNegInvGlue x * expNegInvGlue (1 - x) := by positivity
  have e₂ : 0 ≤ (1 - x)⁻¹ ^ 2 * expNegInvGlue (1 - x) * expNegInvGlue x := by positivity
  show 0 < _ * (expNegInvGlue x + expNegInvGlue (1 - x)) - expNegInvGlue x * (_ + _)
  nlinarith

/-- The sign of the bend is that of its parameter. -/
theorem bend_pos {τ : ℝ} (h : 0 < τ) : 0 < bend τ :=
  mul_pos h (bendFactor_pos τ)

/-- The bend of a negative parameter is negative. -/
theorem bend_neg_of_neg {τ : ℝ} (h : τ < 0) : bend τ < 0 :=
  mul_neg_of_neg_of_pos h (bendFactor_pos τ)

/-- **The horizontal coordinate of the zigzag.** -/
def zigAcross (τ : ℝ) : ℝ :=
  (bend (τ + 3 / 4) + bend (τ - 3 / 4)) / 2

/-- It is smooth. -/
theorem contDiff_zigAcross : ContDiff ℝ ∞ zigAcross :=
  ((contDiff_bend.comp (contDiff_id.add contDiff_const)).add
    (contDiff_bend.comp (contDiff_id.sub contDiff_const))).div_const 2

/-- Before the first extremum it is left of a quarter. -/
theorem zigAcross_lt {τ : ℝ} (h : τ < -(3 / 4)) : zigAcross τ < -(1 / 4) := by
  rw [zigAcross, bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith)]
  linarith [bend_neg_of_neg (τ := τ + 3 / 4) (by linarith)]

/-- After the second extremum it is right of a quarter. -/
theorem lt_zigAcross {τ : ℝ} (h : 3 / 4 < τ) : 1 / 4 < zigAcross τ := by
  rw [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith)]
  linarith [bend_pos (τ := τ - 3 / 4) (by linarith)]

/-- Between the extrema it is within a quarter. -/
theorem abs_zigAcross_lt {τ : ℝ} (h : |τ| < 3 / 4) : |zigAcross τ| < 1 / 4 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have h₃ := bend_pos (τ := τ + 3 / 4) (by linarith)
  have h₄ := bend_neg_of_neg (τ := τ - 3 / 4) (by linarith)
  have h₅ := abs_le.1 (abs_bend_le (τ + 3 / 4))
  have h₆ := abs_le.1 (abs_bend_le (τ - 3 / 4))
  rw [zigAcross, abs_lt]
  constructor <;> linarith

/-- Within an eighth of an extremum its slope is one half. -/
theorem deriv_zigAcross_near {τ : ℝ} (h : |(|τ| - 3 / 4)| ≤ 1 / 8) :
    deriv zigAcross τ = 1 / 2 := by
  have hd : ∀ x : ℝ, HasDerivAt bend (deriv bend x) x := fun x ↦
    (contDiff_bend.differentiable (by simp) x).hasDerivAt
  have e : HasDerivAt zigAcross ((deriv bend (τ + 3 / 4) + deriv bend (τ - 3 / 4)) / 2) τ :=
    (((hd _).comp_add_const τ (3 / 4)).add ((hd _).comp_sub_const τ (3 / 4))).div_const 2
  rw [e.deriv]
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rcases le_total 0 τ with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h₁ h₂
    rw [deriv_bend_eq_zero (τ := τ + 3 / 4)
      ((show (1 / 2 : ℝ) ≤ τ + 3 / 4 by linarith).trans (le_abs_self _)),
      deriv_bend_eq_one (τ := τ - 3 / 4) (by nlinarith)]
    ring
  · rw [abs_of_nonpos h₀] at h₁ h₂
    rw [deriv_bend_eq_one (τ := τ + 3 / 4) (by nlinarith),
      deriv_bend_eq_zero (τ := τ - 3 / 4)
        ((show (1 / 2 : ℝ) ≤ -(τ - 3 / 4) by linarith).trans (neg_le_abs _))]
    ring

/-- **The horizontal coordinate of the births of the zigzag.** -/
def birthAcross (τ : ℝ) : ℝ :=
  smoothTransition ((τ + 2) / 4) - 1 / 2

/-- It is smooth. -/
theorem contDiff_birthAcross : ContDiff ℝ ∞ birthAcross :=
  (smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const 4)).sub
    contDiff_const

/-- It increases. -/
theorem monotone_birthAcross : Monotone birthAcross := fun a b h ↦ by
  have := smoothTransition.monotone (show (a + 2) / 4 ≤ (b + 2) / 4 by linarith)
  unfold birthAcross
  linarith

/-- **It rises strictly inside.** -/
theorem deriv_birthAcross_pos {τ : ℝ} (h : |τ| < 2) : 0 < deriv birthAcross τ := by
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  have hd := deriv_smoothTransition_pos (x := (τ + 2) / 4) (by linarith) (by linarith)
  have e : HasDerivAt birthAcross (deriv smoothTransition ((τ + 2) / 4) * (1 / 4)) τ :=
    (((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp τ
      (((hasDerivAt_id τ).add_const (2 : ℝ)).div_const 4)).sub_const _
  rw [e.deriv]
  positivity

/-- Where the two bends are constant the zigzag is vertical. -/
theorem deriv_zigAcross_eq_zero {τ : ℝ} (h₁ : 1 / 2 ≤ |τ + 3 / 4|) (h₂ : 1 / 2 ≤ |τ - 3 / 4|) :
    deriv zigAcross τ = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt bend (deriv bend x) x := fun x ↦
    (contDiff_bend.differentiable (by simp) x).hasDerivAt
  have e : HasDerivAt zigAcross ((deriv bend (τ + 3 / 4) + deriv bend (τ - 3 / 4)) / 2) τ :=
    (((hd _).comp_add_const τ (3 / 4)).add ((hd _).comp_sub_const τ (3 / 4))).div_const 2
  rw [e.deriv, deriv_bend_eq_zero h₁, deriv_bend_eq_zero h₂, add_zero, zero_div]

end TangleGeneral.DimensionOne
