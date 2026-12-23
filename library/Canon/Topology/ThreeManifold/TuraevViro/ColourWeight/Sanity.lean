import Canon.Topology.ThreeManifold.TuraevViro.ColourWeight
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for the weight of a colour

The weights `|0| = 1`, `|1| = -(q + q⁻¹)` and the recursion `|i + 2| = |1| |i + 1| - |i|`; the
values at `q = 2` and at a primitive sixth root of unity (level `3`); at level `r` the weight
`|r - 1|` vanishes while the weights of the colours `0, …, r - 2` do not; invariance under
`q ↦ q⁻¹`; and the value `0` at `q = 1`.
-/

namespace TuraevViro.ColourWeightSanity

open Complex

/-- The colour `0` has weight `1`. -/
theorem colourWeight_zero (q : ℂ) (hq : q - q⁻¹ ≠ 0) : colourWeight q 0 = 1 := by
  simp [colourWeight, div_self hq]

/-- The colour `1` has weight `-(q + q⁻¹)`. -/
theorem colourWeight_one (q : ℂ) (hq : q - q⁻¹ ≠ 0) : colourWeight q 1 = -(q + q⁻¹) := by
  have h : q ^ 2 - q⁻¹ ^ 2 = (q + q⁻¹) * (q - q⁻¹) := by ring
  simp only [colourWeight, pow_one, Nat.reduceAdd, neg_mul, one_mul, neg_inj]
  rw [h, mul_div_assoc, div_self hq, mul_one]

/-- The weights satisfy the recursion `|i + 2| = |1| |i + 1| - |i|`. -/
theorem colourWeight_add_two (q : ℂ) (hq : q - q⁻¹ ≠ 0) (i : ℕ) :
    colourWeight q (i + 2) = colourWeight q 1 * colourWeight q (i + 1) - colourWeight q i := by
  have h0 : q ≠ 0 := by
    rintro rfl
    simp at hq
  have hab : q * q⁻¹ = 1 := mul_inv_cancel₀ h0
  rw [colourWeight_one q hq]
  simp only [colourWeight]
  generalize q⁻¹ = b at hab
  have key : q ^ (i + 2 + 1) - b ^ (i + 2 + 1) =
      (q + b) * (q ^ (i + 1 + 1) - b ^ (i + 1 + 1)) - (q ^ (i + 1) - b ^ (i + 1)) := by
    linear_combination (b ^ (i + 1) - q ^ (i + 1)) * hab
  rw [key]
  ring

/-- The defining relation without division: `(q - q⁻¹) |i| = (-1)^i (q^(i+1) - q^(-(i+1)))`. -/
theorem sub_inv_mul_colourWeight (q : ℂ) (hq : q - q⁻¹ ≠ 0) (i : ℕ) :
    (q - q⁻¹) * colourWeight q i = (-1) ^ i * (q ^ (i + 1) - q⁻¹ ^ (i + 1)) := by
  rw [colourWeight, mul_left_comm, mul_div_cancel₀ _ hq]

/-- At `q = 2` the colour `1` has weight `-5/2`. -/
theorem colourWeight_two_one : colourWeight 2 1 = -5 / 2 := by
  norm_num [colourWeight]

/-- At `q = 2` the colour `2` has weight `21/4`. -/
theorem colourWeight_two_two : colourWeight 2 2 = 21 / 4 := by
  norm_num [colourWeight]

/-- The weight is unchanged when `q` is replaced by `q⁻¹`. -/
theorem colourWeight_inv (q : ℂ) (i : ℕ) : colourWeight q⁻¹ i = colourWeight q i := by
  simp only [colourWeight, inv_inv]
  rw [← neg_sub (q ^ (i + 1)), ← neg_sub q, neg_div_neg_eq]

/-- At `q = 1`, where `q = q⁻¹`, every weight is `0`. -/
theorem colourWeight_at_one (i : ℕ) : colourWeight 1 i = 0 := by
  simp [colourWeight]

/-- If `q^2` has order `r ≥ 2`, then `q ≠ q⁻¹`. -/
theorem sub_inv_ne_zero_of_isPrimitiveRoot (q : ℂ) (r : ℕ) (hr : 2 ≤ r)
    (hq : IsPrimitiveRoot (q ^ 2) r) : q - q⁻¹ ≠ 0 := by
  intro h
  have h0 : q ≠ 0 := by
    rintro rfl
    have := hq.pow_eq_one
    simp [show r ≠ 0 by omega] at this
  have h1 : q ^ 2 = 1 := by
    have : q = q⁻¹ := sub_eq_zero.1 h
    calc q ^ 2 = q * q := sq q
      _ = q * q⁻¹ := by rw [← this]
      _ = 1 := mul_inv_cancel₀ h0
  rw [h1] at hq
  have := IsPrimitiveRoot.one_left_iff.1 hq
  omega

/-- At level `r`, where `q^2` has order `r`, the weight `|r - 1|` vanishes: the colours stop at
`r - 2`. -/
theorem colourWeight_pred_level (q : ℂ) (r : ℕ) (hr : 1 ≤ r) (hq : IsPrimitiveRoot (q ^ 2) r) :
    colourWeight q (r - 1) = 0 := by
  have h0 : q ≠ 0 := by
    rintro rfl
    have := hq.pow_eq_one
    simp [show r ≠ 0 by omega] at this
  have h1 : q ^ r * q ^ r = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    exact hq.pow_eq_one
  have h2 : q⁻¹ ^ r = q ^ r := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_left h1
  rw [colourWeight, Nat.sub_add_cancel hr, h2, sub_self, zero_div, mul_zero]

/-- At level `r`, where `q^2` has order `r`, the colours `0, …, r - 2` have nonzero weight. -/
theorem colourWeight_ne_zero (q : ℂ) (r i : ℕ) (hi : i + 2 ≤ r) (hq : IsPrimitiveRoot (q ^ 2) r) :
    colourWeight q i ≠ 0 := by
  have hsub := sub_inv_ne_zero_of_isPrimitiveRoot q r (by omega) hq
  have h0 : q ≠ 0 := by
    rintro rfl
    simp at hsub
  intro h
  have h1 := sub_inv_mul_colourWeight q hsub i
  rw [h, mul_zero] at h1
  have h2 : q ^ (i + 1) - q⁻¹ ^ (i + 1) = 0 := by
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact absurd h3 (pow_ne_zero _ (by norm_num))
    · exact h3
  have h3 : (q ^ 2) ^ (i + 1) = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, sq]
    have : q ^ (i + 1) = q⁻¹ ^ (i + 1) := sub_eq_zero.1 h2
    nth_rewrite 2 [this]
    rw [← mul_pow, mul_inv_cancel₀ h0, one_pow]
  have h4 := hq.dvd_of_pow_eq_one _ h3
  have := Nat.le_of_dvd (by omega) h4
  omega

/-- At a primitive sixth root of unity `q`, where `q^2` has order `3`, the weights of the
colours `0` and `1` of level `3` are `1` and `-1`, and the weight `|2|` vanishes. -/
theorem colourWeight_primitive_six (q : ℂ) (hq : IsPrimitiveRoot q 6) :
    colourWeight q 0 = 1 ∧ colourWeight q 1 = -1 ∧ colourWeight q 2 = 0 := by
  have h2 : IsPrimitiveRoot (q ^ 2) 3 := hq.pow (by norm_num) (by norm_num)
  have hsub := sub_inv_ne_zero_of_isPrimitiveRoot q 3 (by norm_num) h2
  have h0 : q ≠ 0 := hq.ne_zero (by norm_num)
  have h6 : q ^ 6 = 1 := hq.pow_eq_one
  have h3 : q ^ 3 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have hq2 : q ^ 2 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  have h3' : q ^ 3 = -1 := by
    have : (q ^ 3 - 1) * (q ^ 3 + 1) = 0 := by linear_combination h6
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h) h3
    · exact eq_neg_of_add_eq_zero_left h
  have hrel : q ^ 2 - q + 1 = 0 := by
    have : (q + 1) * (q ^ 2 - q + 1) = 0 := by linear_combination h3'
    rcases mul_eq_zero.1 this with h | h
    · exfalso
      apply hq2
      have : q = -1 := eq_neg_of_add_eq_zero_left h
      rw [this]
      norm_num
    · exact h
  have hinv : q⁻¹ = 1 - q := inv_eq_of_mul_eq_one_right (by linear_combination -hrel)
  refine ⟨colourWeight_zero q hsub, ?_, ?_⟩
  · rw [colourWeight_one q hsub, hinv]
    ring
  · simpa using colourWeight_pred_level q 3 (by norm_num) h2

/-- A primitive sixth root of unity exists in the complex numbers. -/
theorem exists_isPrimitiveRoot_six : ∃ q : ℂ, IsPrimitiveRoot q 6 :=
  ⟨_, Complex.isPrimitiveRoot_exp 6 (by norm_num)⟩

end TuraevViro.ColourWeightSanity
