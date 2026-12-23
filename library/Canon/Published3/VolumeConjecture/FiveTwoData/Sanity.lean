/-
Tests for the data of Kashaev's sum for the knot 5_2.
-/
import Canon.Published3.VolumeConjecture.FiveTwo
import Canon.Published3.VolumeConjecture.FiveTwoData
import Canon.Published3.VolumeConjecture.RootSum.Sanity

/-!
# Tests for the data of Kashaev's sum for the knot `5₂`

The value of the data at a complex root of unity is the double sum for the knot. At `N = 2` it is
the determinant `7` of the knot, and at a cube root of unity `ω` it is `18 - 5 ω`.
-/

namespace Published3.FiveTwoDataSanity

/-- Link. At a complex number of absolute value `1` the data give Kashaev's double sum. -/
theorem value_fiveTwo (N : ℕ) {q : ℂ} (hq : ‖q‖ = 1) :
    RootSum.fiveTwo.value N q = fiveTwoSum q N := by
  have hconj : ∀ k, qPochhammerSelf q⁻¹ k = (starRingEnd ℂ) (qPochhammerSelf q k) := fun k => by
    simp [qPochhammerSelf, Complex.inv_eq_conj hq]
  refine (RootSum.value_fiveTwo N q).trans
    (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_)
  rw [hconj, zpow_neg]
  norm_cast

/-- Value. For `N = 2` the sum is the determinant `7` of the knot. -/
theorem value_fiveTwo_two : RootSum.fiveTwo.value 2 (-1 : ℚ) = 7 := by
  decide +kernel

/-- Value. At the cube root of unity `2` of the field with `7` elements the sum is `18 - 5 * 2`. -/
theorem value_fiveTwo_three : haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    RootSum.fiveTwo.value 3 (2 : ZMod 7) = 18 - 5 * 2 := by
  decide +kernel

end Published3.FiveTwoDataSanity
