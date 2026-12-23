/-
Tests for the value of the unknot decorated by a power sum.
-/
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.Existence
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.PowerSumValue
import Canon.Published2.HomflyClosure
import Canon.Published2.HomflyPowerSum

/-!
# Tests for the value of the unknot decorated by a power sum

* The evaluation at the unknot, on the skein of the annulus, takes the power sum `P_k` to this
  value.
* For `k = 1` it is the value of a circle.
* For `v = s⁻ᴺ`, the parameters of `sl_N`, it is the power sum `p_k` of the `N` numbers `sᴺ⁻¹`,
  `sᴺ⁻³`, …, `s¹⁻ᴺ`.
* A value at rational parameters.
-/

namespace Published2.HomflyPowerSum.Sanity

open Homfly FramedAnnulus

variable {K : Type*} [Field K] {v s : Kˣ}

/-- **The evaluation of the power sums.**  The power sum `P_k` of the skein of the annulus is taken
to the value by the evaluation at the unknot framed by the plane. -/
theorem apply_powerSum (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (hv : (v : K) ^ 2 ≠ 1)
    {ev : AnnulusAlgebra v s →ₗ[K] K} (h : IsUnknotEvaluation v s ev) {k : ℕ} (hk : 0 < k) :
    ev (powerSum v s k) = unknotValue v s k := by
  have hz : (s : K) - ↑s⁻¹ ≠ 0 := fun e => h.1 (by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 e]
    exact s.mul_inv)
  refine (SkeinStructure.UnknotEvaluation.apply_powerSum_of_skeinTrace hs hv
    ((SkeinStructure.UnknotEvaluation.existsUnique_isUnknotEvaluation hz hv).2 ev h) hk).trans ?_
  simp [unknotValue]

/-- The first power sum is the core of the annulus, and its value is that of a circle. -/
theorem unknotValue_one : unknotValue v s 1 = HomflyClosure.circleValue v s := by
  simp [unknotValue, HomflyClosure.circleValue]

/-- **The parameters of `sl_N`.**  For `v = s⁻ᴺ` the value is the power sum `p_k` of the numbers
`sᴺ⁻¹`, `sᴺ⁻³`, …, `s¹⁻ᴺ`. -/
theorem unknotValue_sl (N : ℕ) (k : ℤ) (hs : s ^ (2 * k) ≠ 1) :
    unknotValue (s ^ (-N : ℤ)) s k =
      ∑ i ∈ Finset.range N, (((s ^ ((N : ℤ) - 1 - 2 * i)) ^ k : Kˣ) : K) := by
  have h0 : ((s ^ k : Kˣ) - (s ^ (-k) : Kˣ) : K) ≠ 0 := fun h => hs <| by
    calc s ^ (2 * k) = s ^ k * s ^ k := by rw [two_mul, zpow_add]
      _ = s ^ k * s ^ (-k) := congrArg (s ^ k * ·) (Units.ext (sub_eq_zero.1 h))
      _ = 1 := by rw [← zpow_add, add_neg_cancel, zpow_zero]
  have h1 : ∀ i ∈ Finset.range N,
      ((s ^ k : Kˣ) - (s ^ (-k) : Kˣ) : K) * (((s ^ ((N : ℤ) - 1 - 2 * i)) ^ k : Kˣ) : K) =
        (((s ^ k) ^ ((N : ℤ) - 2 * i) : Kˣ) : K) -
          ((s ^ k) ^ ((N : ℤ) - 2 * (i + 1 : ℕ)) : Kˣ) := by
    intro i _
    rw [sub_mul, ← Units.val_mul, ← Units.val_mul]
    simp only [← zpow_mul, ← zpow_add]
    congr 3 <;> push_cast <;> ring
  rw [unknotValue, div_eq_iff h0, mul_comm, Finset.mul_sum, Finset.sum_congr rfl h1,
    Finset.sum_range_sub']
  simp only [← zpow_mul]
  congr 3 <;> push_cast <;> ring

/-- The value of `P_2` for `v = 3`, `s = 2`. -/
theorem unknotValue_three_two : unknotValue (Units.mk0 (3 : ℚ) (by norm_num))
    (Units.mk0 2 (by norm_num)) 2 = -64 / 27 := by
  simp [unknotValue]
  norm_num

end Published2.HomflyPowerSum.Sanity
