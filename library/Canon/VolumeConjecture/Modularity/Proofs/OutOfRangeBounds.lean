/-
The condition on the terms out of range for the sums of the knots with triple or quadruple sums.
-/
import Canon.VolumeConjecture.Modularity.Proofs.CuspData
import Canon.VolumeConjecture.Modularity.Proofs.OutOfRangeSeven

/-!
# The real values out of range are below the levels at the saddles

The bounds by multiples of `Λ (π/6) / π` as the condition `OutOfRangeBelow`, at any level above a
decimal bound of that multiple.  For `7₄` the bound is sharpened: the pair of symbols of one of
the two twisted bands is at most the symbol of the outer index where that band leaves the range.

## Main results

* `VolumeConjecture.ModularityAux.outOfRangeBelow_sixTwo`, `outOfRangeBelow_sixThree`: six
  crossings.
* `VolumeConjecture.ModularityAux.outOfRangeBelow_sevenThree`, `outOfRangeBelow_sevenFour`,
  `outOfRangeBelow_sevenFive`, `outOfRangeBelow_sevenSix`, `outOfRangeBelow_sevenSeven`: seven
  crossings.
-/

noncomputable section

open Canon Set
open scoped Real
open Canon.FiveTwo (lobachevsky_le_pi_div_six)
open VolumeConjecture.Expansion

namespace VolumeConjecture.ModularityAux

/-- A multiple of `Λ (π/6) / π` is below `0.5075 / 3.1415` times the multiple. -/
theorem mul_lobachevsky_pi_div_six_div_pi_lt {k : ℝ} (hk : 0 < k) :
    k * lobachevsky (π / 6) / π < k * 0.5075 / 3.1415 := by
  have h : lobachevsky (π / 6) < 0.5075 := Hyperbolic.lobachevsky_pi_div_six_lt
  exact div_lt_div₀ (mul_lt_mul_of_pos_left h hk) Real.pi_gt_d4.le (by positivity) (by norm_num)

/-- The bound as the condition on a level. -/
theorem outOfRangeBelow_of_le {n : ℕ} {D : DilogData n} {k r : ℝ} (hk : 0 < k)
    (hr : k * 0.5075 / 3.1415 ≤ r)
    (h : ∀ z : Fin n → ℝ, (∀ i, z i ∈ Icc (0 : ℝ) 1) →
      (∃ j, (D.term j).realArg z ∉ Ioo (0 : ℝ) 1) →
        D.realValue z ≤ k * lobachevsky (π / 6) / π) :
    OutOfRangeBelow D r := fun z hz hj =>
  (h z hz hj).trans_lt ((mul_lobachevsky_pi_div_six_div_pi_lt hk).trans_le hr)

/-- `Λ (π k) + Λ (π (n - k)) ≤ 2 Λ (π n/2)` for `0 ≤ k ≤ n ≤ 1`. -/
theorem lobachevsky_pi_mul_add_sub_le_half {n k : ℝ} (hk : 0 ≤ k) (hkn : k ≤ n) (hn : n ≤ 1) :
    lobachevsky (π * k) + lobachevsky (π * (n - k)) ≤ 2 * lobachevsky (π * (n / 2)) := by
  have h : lobachevsky (π * k) + lobachevsky (π * (n - k)) ≤
      2 * lobachevsky ((π * k + π * (n - k)) / 2) :=
    Hyperbolic.lobachevsky_add_le_two_mul_midpoint (mul_nonneg Real.pi_pos.le hk)
      (mul_nonneg Real.pi_pos.le (sub_nonneg.2 hkn)) (by nlinarith [Real.pi_pos])
  rwa [show (π * k + π * (n - k)) / 2 = π * (n / 2) by ring] at h

/-- `2 Λ (π n/2) - 3 Λ (π n) ≤ 4 Λ (π/6)` on `[0, 1]`. -/
theorem two_mul_lobachevsky_half_sub_three_le {n : ℝ} (hn : 0 ≤ n) (hn' : n ≤ 1) :
    2 * lobachevsky (π * (n / 2)) - 3 * lobachevsky (π * n) ≤ 4 * lobachevsky (π / 6) := by
  have hb := lobachevsky_pi_mul_bounds hn hn'
  rcases le_total n (1 / 2) with h | h
  · have : 0 ≤ lobachevsky (π * n) := Hyperbolic.lobachevsky_nonneg
      (mul_nonneg Real.pi_pos.le hn) (by nlinarith [Real.pi_pos])
    linarith [lobachevsky_le_pi_div_six (x := n / 2) (by linarith) (by linarith)]
  · have h1 : 2 * lobachevsky (π * (n / 2)) - lobachevsky (2 * (π * (n / 2))) =
        2 * lobachevsky (π / 2 - π * (n / 2)) := Hyperbolic.two_mul_lobachevsky_sub_two_mul _
    rw [show 2 * (π * (n / 2)) = π * n by ring,
      show π / 2 - π * (n / 2) = π * ((1 - n) / 2) by ring] at h1
    linarith [lobachevsky_le_pi_div_six (x := (1 - n) / 2) (by linarith) (by linarith)]

/-- The sum of `7₄`: where a symbol is not strictly in range the real potential is at most
`4 Λ (π/6) / π`. -/
theorem sevenFour_outOfRange_le' {z : Fin 3 → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1)
    (h : ∃ j, (SevenFour.sumData.term j).realArg z ∉ Ioo (0 : ℝ) 1) :
    SevenFour.sumData.realValue z ≤ 4 * lobachevsky (π / 6) / π := by
  obtain ⟨n0, n1⟩ := hz 0
  obtain ⟨k0, k1⟩ := hz 1
  obtain ⟨j0, j1⟩ := hz 2
  have hv : SevenFour.sumData.realValue z = (-4 * lobachevsky (π * z 0) +
      (lobachevsky (π * z 1) + lobachevsky (π * (z 0 - z 1))) +
      (lobachevsky (π * z 2) + lobachevsky (π * (z 0 - z 2)))) / π := by
    rw [DilogData.realValue]
    change -∑ j : Fin 5, _ = _
    simp [SevenFour.sumData, Fin.sum_univ_five, DilogTerm.realArg, Fin.sum_univ_three,
      mul_sub, ← sub_eq_add_neg]
    ring
  rw [hv]
  refine div_le_div_of_nonneg_right ?_ Real.pi_pos.le
  have hN := lobachevsky_pi_mul_bounds n0 n1
  have hz0 : lobachevsky 0 = 0 := by simp [lobachevsky]
  have hπ : lobachevsky (π * 1) = 0 := by rw [SixOne.lobachevsky_pi_mul_one_sub]; simp [hz0]
  -- one band out of range costs at most the outer symbol
  have main : ∀ k j : ℝ, k ≤ 1 → (k = 0 ∨ z 0 ≤ k) → 0 ≤ j → j ≤ 1 →
      -4 * lobachevsky (π * z 0) + (lobachevsky (π * k) + lobachevsky (π * (z 0 - k))) +
        (lobachevsky (π * j) + lobachevsky (π * (z 0 - j))) ≤ 4 * lobachevsky (π / 6) := by
    intro k j hk hk' hj hj'
    rcases le_total j (z 0) with hjn | hjn
    · linarith [lobachevsky_pi_mul_add_sub_le n0 hk hk',
        lobachevsky_pi_mul_add_sub_le_half hj hjn n1, two_mul_lobachevsky_half_sub_three_le n0 n1]
    · linarith [lobachevsky_pi_mul_add_sub_le n0 hk hk',
        lobachevsky_pi_mul_add_sub_le n0 hj' (Or.inr hjn)]
  by_cases hk : z 1 = 0 ∨ z 0 ≤ z 1
  · exact main _ _ k1 hk j0 j1
  by_cases hj : z 2 = 0 ∨ z 0 ≤ z 2
  · linarith [main _ _ j1 hj k0 k1]
  simp only [not_or, not_le] at hk hj
  have k0' := k0.lt_of_ne (Ne.symm hk.1)
  have j0' := j0.lt_of_ne (Ne.symm hj.1)
  have hn : z 0 = 1 := by
    obtain ⟨i, hi⟩ := h
    fin_cases i <;>
      simp [SevenFour.sumData, DilogTerm.realArg, Fin.sum_univ_three] at hi <;>
      linarith [hi (by linarith)]
  have hm : 0 ≤ lobachevsky (π / 6) := by linarith
  rw [hn, hπ, SixOne.lobachevsky_pi_mul_one_sub (z 1), SixOne.lobachevsky_pi_mul_one_sub (z 2)]
  linarith

variable {r : ℝ}

/-- The condition for `6₂`. -/
theorem outOfRangeBelow_sixTwo (hr : 0.647 ≤ r) : OutOfRangeBelow SixTwo.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sixTwo_outOfRange_le

/-- The condition for `6₃`. -/
theorem outOfRangeBelow_sixThree (hr : 0.808 ≤ r) : OutOfRangeBelow SixThree.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sixThree_outOfRange_le

/-- The condition for `7₃`. -/
theorem outOfRangeBelow_sevenThree (hr : 0.647 ≤ r) : OutOfRangeBelow SevenThree.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sevenThree_outOfRange_le

/-- The condition for `7₄`. -/
theorem outOfRangeBelow_sevenFour (hr : 0.647 ≤ r) : OutOfRangeBelow SevenFour.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sevenFour_outOfRange_le'

/-- The condition for `7₅`. -/
theorem outOfRangeBelow_sevenFive (hr : 0.97 ≤ r) : OutOfRangeBelow SevenFive.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sevenFive_outOfRange_le

/-- The condition for `7₆`. -/
theorem outOfRangeBelow_sevenSix (hr : 0.97 ≤ r) : OutOfRangeBelow SevenSix.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sevenSix_outOfRange_le

/-- The condition for `7₇`. -/
theorem outOfRangeBelow_sevenSeven (hr : 1.131 ≤ r) : OutOfRangeBelow SevenSeven.sumData r :=
  outOfRangeBelow_of_le (by norm_num) (le_trans (by norm_num) hr) fun _ => sevenSeven_outOfRange_le

end VolumeConjecture.ModularityAux

end
