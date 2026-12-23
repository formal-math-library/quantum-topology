/-
Tests of the sums at a root of unity.
-/
import Canon.Lemmas.Links3.VolumeConjecture.IndexBox
import Canon.Published3.VolumeConjecture.RootSum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

/-!
# Sums at a root of unity: tests

Kashaev's sums for the knots `4₁` and `5₂` and the general formula of Bettin and Drappeau are values
of sums at a root of unity.  At `N = 2` the sums of the knots are their determinants `5` and `7`.

## Main results

* `Published3.RootSum.value_figureEight`, `Published3.RootSum.value_fiveTwo`: Kashaev's sums.
* `Published3.RootSum.value_quotient`: the sums of Bettin and Drappeau.
-/

namespace Published3.RootSum

open Finset Matrix

variable {K : Type*} [Field K]

/-- A sum over one index with one factor. -/
theorem value_one (a e b c l : ℤ) (s : ℤˣ) (N : ℕ) (q : K) :
    (⟨![![a]], ![s], ![e], !![b], ![c], l⟩ : RootSum (Fin 1) (Fin 1)).value N q =
      (N : K) ^ l * ∑ r ∈ range N, if 0 ≤ a * r ∧ a * r < N then
        q ^ (r * (b * r) + c * r) * qPochhammerSelf (q ^ (s : ℤ)) (a * r).toNat ^ e else 0 := by
  rw [value, sum_filter, sum_box_one]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  simp [term, Matrix.mulVec, dotProduct]

/-- Every power of `2`, with a negative exponent too, is the value at `N = 2` of a sum without
indices and factors. -/
theorem exists_value_eq_zpow (l : ℤ) :
    ∃ D : RootSum (Fin 0) (Fin 0), D.value 2 (-1 : ℚ) = 2 ^ l :=
  ⟨⟨![], ![], ![], 0, ![], l⟩, by simp [value, term]⟩

/-- Kashaev's sum for the figure-eight knot. -/
theorem value_figureEight (N : ℕ) (q : K) :
    (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).value N q =
      ∑ r ∈ range N, qPochhammerSelf q r * qPochhammerSelf q⁻¹ r := by
  rw [value, sum_filter, sum_box_one]
  simp only [zpow_zero, one_mul]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.1 hr
  simp [term, Fin.forall_fin_two, this]

/-- Kashaev's sum for the figure-eight knot at a complex root of unity: the sum of the squares
of the absolute values of the factorials. -/
theorem value_figureEight_normSq (N : ℕ) (q : ℂ) (hq : ‖q‖ = 1) :
    (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).value N q =
      ∑ r ∈ range N, (‖qPochhammerSelf q r‖ : ℂ) ^ 2 := by
  rw [value_figureEight]
  refine sum_congr rfl fun r _ => ?_
  have h : qPochhammerSelf q⁻¹ r = (starRingEnd ℂ) (qPochhammerSelf q r) := by
    simp [qPochhammerSelf, Complex.inv_eq_conj hq]
  rw [h, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

/-- Kashaev's sum for the knot `5₂`.  The last linear form has the exponent `0`: it gives the
condition `k ≤ l`. -/
theorem value_fiveTwo (N : ℕ) (q : K) :
    (⟨![![0, 1], ![1, 0], ![-1, 1]], ![1, -1, 1], ![2, -1, 0], !![0, -1; 0, 0], ![-1, 0], 0⟩ :
      RootSum (Fin 2) (Fin 3)).value N q = ∑ l ∈ range N, ∑ k ∈ range (l + 1),
        qPochhammerSelf q l ^ 2 / qPochhammerSelf q⁻¹ k * q ^ (-(k * (l + 1)) : ℤ) := by
  rw [value, sum_filter, sum_box_two, sum_comm]
  simp only [zpow_zero, one_mul]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  rw [← inter_eq_right.2 (range_subset_range.2 (Nat.succ_le_of_lt hl)), ← sum_ite_mem]
  refine sum_congr rfl fun k hk => ?_
  have hk := mem_range.1 hk
  by_cases hkl : k < l + 1
  · rw [if_pos (mem_range.2 hkl), if_pos (by simp [Fin.forall_fin_succ]; omega)]
    have h : ![(k : ℤ), l] ⬝ᵥ !![0, -1; 0, 0] *ᵥ ![(k : ℤ), l] + ![-1, 0] ⬝ᵥ ![(k : ℤ), l] =
        -(k * (l + 1)) := by
      simp [mulVec, dotProduct]
      ring
    simp only [term, h]
    simp [Fin.prod_univ_three, div_eq_mul_inv, mul_comm]
  · rw [if_neg (mt mem_range.1 hkl), if_neg fun h => hkl ?_]
    have := h 2
    simp at this
    omega

/-- The sums of Bettin and Drappeau: the summand is a quotient of products of factorials and of
their conjugates, at linear forms of the indices with values from `0` to `N - 1`.  Their factorials
are divided by `√N`; here these factors are in front of the sum. -/
theorem value_quotient {ι : Type*} [Fintype ι] [DecidableEq ι] {m : Fin 4 → ℕ}
    (form : ∀ i, Fin (m i) → ι → ℤ) (l : ℤ) (N : ℕ) (q : K) :
    (⟨fun j => form j.1 j.2, fun j => ![1, -1, 1, -1] j.1, fun j => ![1, 1, -1, -1] j.1, 0, 0, l⟩ :
      RootSum ι (Σ i, Fin (m i))).value N q =
      (N : K) ^ l * ∑ r ∈ Fintype.piFinset fun _ => Ico 0 (N : ℤ) with
        ∀ i j, form i j ⬝ᵥ r ∈ Ico 0 (N : ℤ),
          ((∏ j, qPochhammerSelf q (form 0 j ⬝ᵥ r).toNat) *
            ∏ j, qPochhammerSelf q⁻¹ (form 1 j ⬝ᵥ r).toNat) /
          ((∏ j, qPochhammerSelf q (form 2 j ⬝ᵥ r).toNat) *
            ∏ j, qPochhammerSelf q⁻¹ (form 3 j ⬝ᵥ r).toNat) := by
  unfold value
  congr 1
  refine sum_congr (by simp [Sigma.forall]) fun r _ => ?_
  simp [term, Fintype.prod_sigma, Fin.prod_univ_four, div_eq_mul_inv, mul_assoc, mul_comm]

/-- At `N = 2` the sum of the figure-eight knot is its determinant `5`. -/
theorem value_figureEight_two :
    (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).value 2 (-1 : ℚ) =
      5 := by
  decide +kernel

/-- At `N = 2` the sum of the knot `5₂` is its determinant `7`. -/
theorem value_fiveTwo_two :
    (⟨![![0, 1], ![1, 0], ![-1, 1]], ![1, -1, 1], ![2, -1, 0], !![0, -1; 0, 0], ![-1, 0], 0⟩ :
      RootSum (Fin 2) (Fin 3)).value 2 (-1 : ℚ) = 7 := by
  decide +kernel

/-- At the cube root of unity `2` of the field with `7` elements the sum of the figure-eight knot is
`1 + 3 + 9 = 13`. -/
theorem value_figureEight_three : haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    (⟨![![1], ![1]], ![1, -1], ![1, 1], 0, 0, 0⟩ : RootSum (Fin 1) (Fin 2)).value 3 (2 : ZMod 7) =
      13 := by
  decide +kernel

/-- A sum over two indices `x`, `y` at the cube root of unity `2` of the field with `7` elements:
`3 ∑ 2 ^ (x ^ 2 + 2 x y + x + y) (2⁻¹)_(x - y) / (2)_(2 y - x)`. -/
theorem value_two_indices : haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
    (⟨![![1, -1], ![-1, 2]], ![-1, 1], ![1, -1], !![1, 0; 2, 0], ![1, 1], 1⟩ :
      RootSum (Fin 2) (Fin 2)).value 3 (2 : ZMod 7) = 6 := by
  decide +kernel

end Published3.RootSum
