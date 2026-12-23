import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Crossing
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Profile

/-!
# The zigzag below the middle

Where the height of the zigzag is below one it is either before its maximum, a vertical line, or
in the extremum about the minimum, which it covers.  It is symmetrical about the origin.

## Main results

* `TangleGeneral.DimensionOne.zigHeight_lt_one_cases`: the two parts.
* `TangleGeneral.DimensionOne.exists_extremum_parameter`: the extremum is covered.
-/

open Real Set

noncomputable section

namespace TangleGeneral.DimensionOne

variable {τ : ℝ}

/-- The smooth step is symmetrical. -/
theorem smoothTransition_reflect (x : ℝ) : smoothTransition (1 - x) = 1 - smoothTransition x := by
  rw [smoothTransition, smoothTransition, sub_sub_cancel, eq_sub_iff_add_eq,
    add_comm (expNegInvGlue (1 - x)) (expNegInvGlue x), ← add_div, add_comm, div_eq_one_iff_eq]
  exact (smoothTransition.pos_denom x).ne'

/-- The height of the zigzag is odd. -/
theorem zigHeight_neg (τ : ℝ) : zigHeight (-τ) = -zigHeight τ := by
  have e : zigStep (-τ) = 1 - zigStep τ := by
    rw [zigStep, zigStep, ← smoothTransition_reflect]
    ring_nf
  rw [zigHeight, zigHeight, e]
  ring

/-- The horizontal coordinate of the zigzag is odd. -/
theorem zigAcross_neg (τ : ℝ) : zigAcross (-τ) = -zigAcross τ := by
  rw [zigAcross, zigAcross, show -τ + 3 / 4 = -(τ - 3 / 4) by ring,
    show -τ - 3 / 4 = -(τ + 3 / 4) by ring, bend_neg, bend_neg]
  ring

/-- **Below one it is before the maximum or after the middle has begun.** -/
theorem zigHeight_lt_one_cases (h : zigHeight τ < 1) : τ < -(5 / 4) ∨ -(1 / 4) < τ := by
  by_contra hn
  rw [not_or, not_lt, not_lt] at hn
  rw [zigHeight_of_le (by linarith [hn.2])] at h
  nlinarith [mul_nonneg (sub_nonneg.2 hn.2) (show 0 ≤ τ + 5 / 4 by linarith [hn.1])]

/-- Before the maximum it is vertical. -/
theorem zigAcross_before (h : τ ≤ -(5 / 4)) : zigAcross τ = -(1 / 2) := by
  rw [zigAcross, bend_of_le_neg_half (τ := τ + 3 / 4) (by linarith),
    bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith)]
  norm_num

/-- In the middle it is vertical at the origin. -/
theorem zigAcross_middle (h : |τ| ≤ 1 / 4) : zigAcross τ = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith),
    bend_of_le_neg_half (τ := τ - 3 / 4) (by linarith)]
  norm_num

/-- After the middle it is the bend about a quarter. -/
theorem zigAcross_after (h : 1 / 4 ≤ τ) : zigAcross τ = 1 / 4 + bend (τ - 3 / 4) / 2 := by
  rw [zigAcross, bend_of_half_le (τ := τ + 3 / 4) (by linarith)]
  ring

/-- In the middle the height is not below minus three halves. -/
theorem neg_le_zigHeight_middle (h : |τ| ≤ 1 / 4) : -(3 / 2) ≤ zigHeight τ := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  have hs₀ : (0 : ℝ) ≤ zigStep τ := smoothTransition.nonneg _
  have hs₁ : zigStep τ ≤ 1 := smoothTransition.le_one _
  have e₁ : -(3 / 2) ≤ 2 - 2 * (τ + 3 / 4) ^ 2 := by nlinarith
  have e₂ : -(3 / 2) ≤ 2 * (τ - 3 / 4) ^ 2 - 2 := by nlinarith
  rw [zigHeight]
  nlinarith [mul_le_mul_of_nonneg_left e₁ (sub_nonneg.2 hs₁), mul_le_mul_of_nonneg_left e₂ hs₀]

/-- In the middle it falls steeply. -/
theorem zigHeightSlope_middle (h : |τ| ≤ 1 / 4) : zigHeightSlope τ ≤ -2 := by
  rcases le_or_gt |τ| (1 / 8) with h' | h'
  · linarith [zigHeightSlope_le h']
  · rw [zigHeightSlope_of_abs h'.le]
    linarith

/-- **The extremum is covered**: a parameter of the extremum below one in height is attained, past
the middle by the same one, before it in the middle. -/
theorem exists_extremum_parameter {v : ℝ} (h : 2 * v ^ 2 < 3) :
    ∃ φ, -(1 / 4) < φ ∧ zigHeight φ + 2 = 2 * v ^ 2 ∧
      zigAcross φ = 1 / 4 + bend v / 2 := by
  rcases le_or_gt (-(1 / 2)) v with hv | hv
  · refine ⟨v + 3 / 4, by linarith, ?_, ?_⟩
    · rw [zigHeight_of_ge (by linarith)]
      ring
    · rw [zigAcross_after (by linarith), add_sub_cancel_right]
  · have hc : Continuous zigHeight := continuous_iff_continuousAt.2 fun x ↦ by
      have e : zigMix 0 0 0 = zigHeight := funext fun y ↦ by simp [zigMix]
      exact e ▸ (hasDerivAt_zigMix 0 0 0 x).continuousAt
    obtain ⟨φ, hφ, e⟩ := intermediate_value_Icc' (show (-(3 / 4) : ℝ) ≤ 1 / 4 by norm_num)
      hc.continuousOn (show 2 * v ^ 2 - 2 ∈ Icc (zigHeight (1 / 4)) (zigHeight (-(3 / 4))) by
        rw [zigHeight_of_ge (by norm_num), zigHeight_of_le (by norm_num)]
        constructor <;> nlinarith)
    have hφ' : -(1 / 4) < φ := (zigHeight_lt_one_cases (by linarith [e])).resolve_left
      (by linarith [hφ.1])
    refine ⟨φ, hφ', by rw [e]; ring, ?_⟩
    rw [zigAcross_middle (abs_le.2 ⟨hφ'.le, hφ.2⟩), bend_of_le_neg_half hv.le]
    norm_num

/-- The vertical line before the maximum reaches every height below one. -/
theorem exists_line_parameter {c : ℝ} (h : c < 1) : ∃ φ, φ ≤ -(5 / 4) ∧ zigHeight φ = c := by
  have h2 : 1 / 2 ≤ √((2 - c) / 2) := Real.le_sqrt_of_sq_le (by linarith)
  refine ⟨-(3 / 4) - √((2 - c) / 2), by linarith, ?_⟩
  rw [zigHeight_of_le (by linarith), show -(3 / 4) - √((2 - c) / 2) + 3 / 4 = -√((2 - c) / 2) by
    ring, neg_sq, Real.sq_sqrt (by linarith)]
  ring

end TangleGeneral.DimensionOne
