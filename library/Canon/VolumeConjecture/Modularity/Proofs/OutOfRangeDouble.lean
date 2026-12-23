/-
The condition on the terms out of range for the sums of the knots with double sums.
-/
import Canon.VolumeConjecture.Modularity.Proofs.FiveTwoData
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeBounds
import Canon.VolumeConjecture.Modularity.Proofs.SixOneData

/-!
# The terms out of range for `5₂` and `6₁`

At a point of the unit square where a symbol is not strictly in range the real potential of either
double sum is at most `2 Λ (π/6) / π`, which is below `0.324`.

## Main results

* `VolumeConjecture.ModularityAux.outOfRangeBelow_fiveTwo`, `outOfRangeBelow_sixOne`.
-/

noncomputable section

open Canon Set
open scoped Real
open Canon.FiveTwo (lobachevsky_le_pi_div_six)
open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- The sum of `5₂`: where a symbol is not strictly in range the real potential is at most
`2 Λ (π/6) / π`. -/
theorem fiveTwoData_outOfRange_le {z : Fin 2 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (fiveTwoData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    fiveTwoData.realValue z ≤ 2 * lobachevsky (π / 6) / π := by
  obtain ⟨k0, k1⟩ := hz 0
  obtain ⟨l0, l1⟩ := hz 1
  have hneg : lobachevsky (π * (1 - z 1)) = -lobachevsky (π * z 1) := by
    rw [SixOne.lobachevsky_pi_mul_one_sub (z 1), neg_neg]
  have hv : fiveTwoData.realValue z =
      (lobachevsky (π * z 0) + 2 * lobachevsky (π * (1 - z 1))) / π := by
    rw [hneg, DilogData.realValue]
    change -∑ j : Fin 3, _ = _
    simp [fiveTwoData, Fin.sum_univ_three, DilogTerm.realArg, Fin.sum_univ_two]
    ring
  rcases le_or_gt (z 1) (z 0) with hlk | hkl
  · rw [hv]
    exact fiveTwo_outOfRange_le k1 l0 hlk
  -- otherwise an index is on the boundary
  have hk := lobachevsky_pi_mul_bounds k0 k1
  have hl := lobachevsky_pi_mul_bounds l0 l1
  have hbd : z 0 = 0 ∨ z 1 = 1 := by
    by_contra! hne
    have k0' := k0.lt_of_ne (Ne.symm hne.1)
    have l1' := l1.lt_of_ne hne.2
    obtain ⟨j, hj⟩ := h
    fin_cases j <;> simp [fiveTwoData, DilogTerm.realArg, Fin.sum_univ_two] at hj <;>
      linarith [hj (by linarith)]
  rw [hv, hneg]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hz0 : lobachevsky 0 = 0 := by simp [lobachevsky]
  rcases hbd with h0 | h1
  · rw [h0, mul_zero, hz0]
    linarith
  · have e : lobachevsky (π * z 1) = 0 := by
      rw [SixOne.lobachevsky_pi_mul_one_sub (z 1), h1, sub_self, mul_zero, hz0, neg_zero]
    rw [e]
    linarith

/-- The sum of `6₁`: where a symbol is not strictly in range the real potential is at most
`2 Λ (π/6) / π`. -/
theorem sixOneData_outOfRange_le {z : Fin 2 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (sixOneData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    sixOneData.realValue z ≤ 2 * lobachevsky (π / 6) / π := by
  obtain ⟨n0, n1⟩ := hz 0
  obtain ⟨k0, k1⟩ := hz 1
  have hv : sixOneData.realValue z = (-3 * lobachevsky (π * z 0) +
      (lobachevsky (π * z 1) + lobachevsky (π * (z 0 - z 1)))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 3, _ = _
    simp [sixOneData, Fin.sum_univ_three, DilogTerm.realArg, Fin.sum_univ_two, ← sub_eq_add_neg]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hn := lobachevsky_pi_mul_bounds n0 n1
  by_cases hk : z 1 = 0 ∨ z 0 ≤ z 1
  · linarith [lobachevsky_pi_mul_add_sub_le n0 k1 hk]
  simp only [not_or, not_le] at hk
  have k0' := k0.lt_of_ne (Ne.symm hk.1)
  have hn1 : z 0 = 1 := by
    obtain ⟨j, hj⟩ := h
    fin_cases j <;>
      simp [sixOneData, DilogTerm.realArg, Fin.sum_univ_two] at hj <;>
      linarith [hj (by linarith)]
  have hπ : lobachevsky (π * 1) = 0 := by
    rw [SixOne.lobachevsky_pi_mul_one_sub]
    simp [show lobachevsky 0 = 0 by simp [lobachevsky]]
  rw [hn1, hπ] at hn ⊢
  rw [SixOne.lobachevsky_pi_mul_one_sub (z 1)]
  linarith

variable {r : ℝ}

/-- The condition for `5₂`. -/
theorem outOfRangeBelow_fiveTwo (hr : 0.324 ≤ r) : OutOfRangeBelow fiveTwoData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => fiveTwoData_outOfRange_le

/-- The condition for `6₁`. -/
theorem outOfRangeBelow_sixOne (hr : 0.324 ≤ r) : OutOfRangeBelow sixOneData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sixOneData_outOfRange_le

end VolumeConjecture.ModularityAux

end
