import Canon.TangleGeneral.Higher.Proofs.Members.Bowl
import Canon.TangleGeneral.Higher.Proofs.Morse.BirthMember

/-!
# The weights of Morse heights

The model height of a Morse point of index `j` is the sum of the squares of the horizontal
coordinates with weights which are negative on the last `j` of them, the rows, and large on the
others; from `j = n + 1` on all are negative.  So the weighted squares are positive where the
negative coordinates vanish and negative where the others do.

## Main definitions

* `TangleGeneral.Higher.morseWeight`: the weights.

## Main results

* `TangleGeneral.Higher.Member.sum_morseWeight_pos`, `sum_morseWeight_neg`: the signs.
-/

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {j : ℕ}

/-- The weights of a Morse height: negative on the rows, large on the other coordinates. -/
def morseWeight (k n j : ℕ) (r : Fin (k + n)) : ℝ :=
  if j ≤ n then (if k + n ≤ (r : ℕ) + j then -3 else 40 * ((n : ℝ) + 1)) else -4

/-- On a row the weight is three below zero. -/
theorem morseWeight_row {r : Fin (k + n)} (hj : j ≤ n) (hr : k + n ≤ (r : ℕ) + j) :
    morseWeight k n j r = -3 := by
  simp [morseWeight, hj, hr]

/-- Off the rows it is forty times the dimension. -/
theorem morseWeight_other {r : Fin (k + n)} (hj : j ≤ n) (hr : ¬ k + n ≤ (r : ℕ) + j) :
    morseWeight k n j r = 40 * ((n : ℝ) + 1) := by
  simp [morseWeight, hj, hr]

/-- At the top index all weights are negative. -/
theorem morseWeight_top {r : Fin (k + n)} (hj : ¬ j ≤ n) : morseWeight k n j r = -4 := by
  simp [morseWeight, hj]

namespace Member

/-- Where the negative coordinates vanish the weighted squares are positive. -/
theorem sum_morseWeight_pos {x : Fin (k + n) → ℝ}
    (h : ∀ r, morseWeight k n j r < 0 → x r = 0) (hx : x ≠ 0) :
    0 < ∑ r, morseWeight k n j r * (x r * x r) := by
  have hnn : ∀ r, 0 ≤ morseWeight k n j r * (x r * x r) := fun r ↦ by
    rcases le_or_gt 0 (morseWeight k n j r) with hw | hw
    · exact mul_nonneg hw (mul_self_nonneg _)
    · simp [h r hw]
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hx
  refine Finset.sum_pos' (fun r _ ↦ hnn r) ⟨r, Finset.mem_univ r, (hnn r).lt_of_ne' ?_⟩
  have hw : morseWeight k n j r ≠ 0 := by
    unfold morseWeight
    split_ifs <;> positivity
  exact mul_ne_zero hw (mul_ne_zero hr hr)

/-- On the rows the weighted squares are negative. -/
theorem sum_morseWeight_neg {x : Fin (k + n) → ℝ}
    (h : j ≤ n → ∀ r : Fin (k + n), ¬ k + n ≤ (r : ℕ) + j → x r = 0) (hx : x ≠ 0) :
    ∑ r, morseWeight k n j r * (x r * x r) < 0 := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hx
  refine Finset.sum_neg' (fun i _ ↦ ?_) ⟨r, Finset.mem_univ r, ?_⟩
  · by_cases hj : j ≤ n
    · by_cases hi : k + n ≤ (i : ℕ) + j
      · rw [morseWeight_row hj hi]
        nlinarith [mul_self_nonneg (x i)]
      · simp [h hj i hi]
    · rw [morseWeight_top hj]
      nlinarith [mul_self_nonneg (x i)]
  · by_cases hj : j ≤ n
    · have hrow : k + n ≤ (r : ℕ) + j := by_contra fun hc ↦ hr (h hj r hc)
      rw [morseWeight_row hj hrow]
      nlinarith [mul_self_pos.2 hr]
    · rw [morseWeight_top hj]
      nlinarith [mul_self_pos.2 hr]

end Member

end TangleGeneral.Higher
