import Canon.VolumeConjecture.Proofs.Counterexample.Growth

/-!
# The recurrence in the colour

The figure-eight values, as functions of the distance `x` to the multiples of `N`, satisfy a
three-term recurrence with a bounded inhomogeneous term.  At an angle `A` with `b = π/N` the
middle coefficient is `sin A (4 cos² A - 2 cos A - 4 cos² b)`.

## Main definitions

* `ConjectureProofs.VolumeConjecture.Cable.angleTerm`, `angleSum`: the terms and the sums.

## Main results

* `ConjectureProofs.VolumeConjecture.Cable.angleSum_recurrence`: the recurrence.
* `ConjectureProofs.VolumeConjecture.Cable.angleSum_eq_shortSum`: the values in `x`.
-/

open Finset Real

noncomputable section

namespace ConjectureProofs.VolumeConjecture.Cable

/-- The term `2 sin (A/2) ∏_{i ≤ n} (2 cos A - 2 cos (2 i b))`. -/
def angleTerm (b A : ℝ) (n : ℕ) : ℝ :=
  2 * sin (A / 2) * ∏ i ∈ range n, (2 * cos A - 2 * cos (2 * b * ((i : ℝ) + 1)))

/-- The sum of the terms up to the index `L`. -/
def angleSum (b : ℝ) (L : ℕ) (A : ℝ) : ℝ :=
  ∑ n ∈ range (L + 1), angleTerm b A n

/-- The terms do not depend on the sign of `b`. -/
theorem angleTerm_neg (b A : ℝ) (n : ℕ) : angleTerm (-b) A n = angleTerm b A n := by
  simp only [angleTerm, mul_neg, neg_mul, cos_neg]

/-- A shift of the angle by `2 b` raises the index by one. -/
theorem angleTerm_shift (b A : ℝ) (n : ℕ) :
    angleTerm b (A + 2 * b) (n + 1) =
      angleTerm b A n * (2 * cos (A + 2 * b * ((n : ℝ) + 1) + b) - 2 * cos b) := by
  induction n with
  | zero =>
    simp only [angleTerm, prod_range_succ, prod_range_zero, Nat.cast_zero, zero_add, one_mul,
      mul_one]
    rw [← mul_sub, ← mul_sub, cos_sub_cos, cos_sub_cos,
      show (A + 2 * b + 2 * b) / 2 = (A + 4 * b) / 2 by ring,
      show (A + 2 * b - 2 * b) / 2 = A / 2 by ring,
      show (A + 2 * b + b + b) / 2 = (A + 4 * b) / 2 by ring,
      show (A + 2 * b + b - b) / 2 = (A + 2 * b) / 2 by ring]
    ring
  | succ n ih =>
    have h1 : angleTerm b (A + 2 * b) (n + 1 + 1) = angleTerm b (A + 2 * b) (n + 1) *
        (2 * cos (A + 2 * b) - 2 * cos (2 * b * ((n : ℝ) + 1 + 1))) := by
      rw [angleTerm, angleTerm, prod_range_succ, Nat.cast_succ]
      ring
    have h2 : angleTerm b A (n + 1) =
        angleTerm b A n * (2 * cos A - 2 * cos (2 * b * ((n : ℝ) + 1))) := by
      rw [angleTerm, angleTerm, prod_range_succ]
      ring
    rw [h1, h2, ih, Nat.cast_succ, mul_assoc (angleTerm b A n), mul_assoc (angleTerm b A n)]
    congr 1
    set B := 2 * b * ((n : ℝ) + 1)
    rw [show 2 * b * ((n : ℝ) + 1 + 1) = B + 2 * b by simp only [B]; ring]
    rw [← mul_sub, ← mul_sub, ← mul_sub, ← mul_sub, cos_sub_cos, cos_sub_cos, cos_sub_cos,
      cos_sub_cos, show (A + B + b + b) / 2 = (A + B + 2 * b) / 2 by ring,
      show (A + B + b - b) / 2 = (A + B) / 2 by ring,
      show (A + 2 * b + (B + 2 * b)) / 2 = (A + B + 4 * b) / 2 by ring,
      show (A + 2 * b - (B + 2 * b)) / 2 = (A - B) / 2 by ring,
      show (A + (B + 2 * b) + b + b) / 2 = (A + B + 4 * b) / 2 by ring,
      show (A + (B + 2 * b) + b - b) / 2 = (A + B + 2 * b) / 2 by ring]
    ring

/-- A shift of the angle by `-2 b` raises the index by one. -/
theorem angleTerm_shift_neg (b A : ℝ) (n : ℕ) :
    angleTerm b (A - 2 * b) (n + 1) =
      angleTerm b A n * (2 * cos (A - 2 * b * ((n : ℝ) + 1) - b) - 2 * cos b) := by
  have h := angleTerm_shift (-b) A n
  rw [angleTerm_neg, angleTerm_neg, cos_neg] at h
  rw [show A + 2 * -b = A - 2 * b by ring,
    show A + 2 * -b * ((n : ℝ) + 1) + -b = A - 2 * b * ((n : ℝ) + 1) - b by ring] at h
  exact h

/-- **The recurrence in the colour.** -/
theorem angleSum_recurrence (b A : ℝ) {L : ℕ} (hL : angleTerm b A L = 0) :
    ∃ r : ℝ, |r| ≤ 8 ∧
      sin (A - b) * angleSum b L (A + 2 * b) + sin (A + b) * angleSum b L (A - 2 * b) =
        sin A * (4 * cos A ^ 2 - 2 * cos A - 4 * cos b ^ 2) * angleSum b L A + r := by
  refine ⟨sin (A - b) * angleTerm b (A + 2 * b) 0 + sin (A + b) * angleTerm b (A - 2 * b) 0 +
    2 * (sin A * cos A) * angleTerm b A 0, ?_, ?_⟩
  · have hone : ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 2 → |x * y| ≤ 2 := fun x y hx hy => by
      rw [abs_mul]
      exact (mul_le_mul hx hy (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hT : ∀ B : ℝ, |angleTerm b B 0| ≤ 2 := fun B => by
      rw [angleTerm, prod_range_zero, mul_one, abs_mul, abs_two]
      exact mul_le_of_le_one_right zero_le_two (abs_sin_le_one _)
    have hs : |sin A * cos A| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_sin_le_one _) (abs_nonneg _) (abs_cos_le_one _)
    calc _ ≤ |sin (A - b) * angleTerm b (A + 2 * b) 0| +
          |sin (A + b) * angleTerm b (A - 2 * b) 0| +
          |2 * (sin A * cos A) * angleTerm b A 0| := abs_add_three _ _ _
      _ ≤ 2 + 2 + 4 := by
          gcongr
          · exact hone _ _ (abs_sin_le_one _) (hT _)
          · exact hone _ _ (abs_sin_le_one _) (hT _)
          · rw [mul_assoc, abs_mul, abs_two]
            linarith [hone _ _ hs (hT A)]
      _ = 8 := by norm_num
  · have hkey : ∀ n, sin (A - b) * angleTerm b (A + 2 * b) (n + 1) +
        sin (A + b) * angleTerm b (A - 2 * b) (n + 1) =
        sin A * (4 * cos A ^ 2 - 4 * cos b ^ 2) * angleTerm b A n -
          2 * (sin A * cos A) * angleTerm b A (n + 1) := by
      intro n
      rw [angleTerm_shift, angleTerm_shift_neg,
        show angleTerm b A (n + 1) =
          angleTerm b A n * (2 * cos A - 2 * cos (2 * b * ((n : ℝ) + 1))) by
          rw [angleTerm, angleTerm, prod_range_succ]; ring]
      set B := 2 * b * ((n : ℝ) + 1)
      have h1 := sin_sq_add_cos_sq b
      simp only [sin_add, sin_sub, cos_add, cos_sub]
      linear_combination (4 * cos A * cos B * sin A * angleTerm b A n) * h1
    have hshift : ∀ C : ℝ, angleSum b L C =
        (∑ n ∈ range L, angleTerm b C (n + 1)) + angleTerm b C 0 := fun C => sum_range_succ' _ L
    have hinit : ∑ n ∈ range L, angleTerm b A n = angleSum b L A := by
      rw [angleSum, sum_range_succ, hL, add_zero]
    have htail : ∑ n ∈ range L, angleTerm b A (n + 1) = angleSum b L A - angleTerm b A 0 := by
      rw [hshift A, add_sub_cancel_right]
    have hsum := Finset.sum_congr rfl fun n (_ : n ∈ range L) => hkey n
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, hinit,
      htail] at hsum
    rw [hshift (A + 2 * b), hshift (A - 2 * b)]
    linear_combination hsum

variable {N : ℕ}

/-- At the angle `2 π x / N` the terms from the index `x` on vanish. -/
theorem angleTerm_eq_zero (N : ℕ) {x n : ℕ} (h : x ≤ n) :
    angleTerm (π / N) (2 * (π / N) * x) n = 0 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp [angleTerm]
  refine mul_eq_zero_of_right _ (prod_eq_zero (i := x - 1) (mem_range.2 (by omega)) ?_)
  rw [Nat.cast_sub hx, Nat.cast_one, sub_add_cancel, sub_self]

/-- At the angle `2 π x / N` the sums are `2 sin (π x / N)` times the values. -/
theorem angleSum_eq_shortSum (N : ℕ) {x L : ℕ} (h : x ≤ L + 1) :
    angleSum (π / N) L (2 * (π / N) * x) = sine N x * shortSum N x := by
  rw [angleSum, ← sum_range_add_sum_Ico _ h,
    sum_eq_zero (s := Ico x (L + 1)) fun n hn =>
      angleTerm_eq_zero N (Finset.mem_Ico.1 hn).1, add_zero, shortSum, mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [angleTerm, sine, show 2 * (π / (N : ℝ)) * x / 2 = π * x / N by ring]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [cosDiff, show 2 * (π / (N : ℝ)) * x = 2 * π * x / N by ring,
    show 2 * (π / (N : ℝ)) * ((i : ℝ) + 1) = 2 * π * ((i + 1 : ℕ) : ℝ) / N by push_cast; ring]

end ConjectureProofs.VolumeConjecture.Cable
