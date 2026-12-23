import Canon.Other.Proofs.Lemmas.Subfactor.JonesSubfactor
import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.Factor
import Canon.Other.Proofs.Lemmas.Subfactor.GroupIndex
import Canon.Other.Proofs.Lemmas.Subfactor.AffineGroup
import Canon.Other.Proofs.Lemmas.Subfactor.Averaging

/-!
# Subfactors of every allowed index

The path models give subfactors of index `4cos²(π/n)` and of every finite index at least `4`; an
inclusion of group factors gives index `∞`.

## Main results

* `Canon.Subfactor.exists_index_eq_cos`
* `Canon.Subfactor.exists_index_eq_of_four_le`
-/

open scoped ENNReal

namespace Canon.Subfactor

open PathModel Canon.GroupAlgebra AffineGroup

theorem exists_index_eq_sq {δ : ℝ} (hδ : IsAdmissible δ) (h1 : 1 < δ) :
    ∃ (M : Type) (_ : CStarAlgebra M) (_ : FiniteVonNeumannAlgebra M) (_ : IIOneFactor M)
      (N : Subfactor M), N.index = ENNReal.ofReal (δ ^ 2) := by
  have h := (isJonesGenerated hδ).exists_subfactor_index_eq
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ h1 two_ne_zero))
  simpa using h

/-- For `n ≥ 3` the number `4cos²(π/n)` is the index of a subfactor. -/
theorem exists_index_eq_cos {n : ℕ} (hn : 3 ≤ n) :
    ∃ (M : Type) (_ : CStarAlgebra M) (_ : FiniteVonNeumannAlgebra M) (_ : IIOneFactor M)
      (N : Subfactor M), N.index = ENNReal.ofReal (4 * Real.cos (Real.pi / n) ^ 2) := by
  rcases hn.eq_or_lt with rfl | h4
  · refine ⟨(groupVonNeumannAlgebra affine).toStarSubalgebra, inferInstance, inferInstance,
      inferInstance, Subfactor.self _, ?_⟩
    rw [(index_eq_one_iff _).2 fun x => mem_self x, Nat.cast_ofNat, Real.cos_pi_div_three]
    norm_num
  · have hpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlt : Real.cos (Real.pi / 3) < Real.cos (Real.pi / n) := by
      refine Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) ?_
      exact div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by exact_mod_cast h4)
    rw [Real.cos_pi_div_three] at hlt
    have := exists_index_eq_sq (isAdmissible_two_mul_cos hn) (by linarith)
    rwa [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at this

/-- Every element of `[4, ∞]` is the index of a subfactor. -/
theorem exists_index_eq_of_four_le {r : ℝ≥0∞} (hr : 4 ≤ r) :
    ∃ (M : Type) (_ : CStarAlgebra M) (_ : FiniteVonNeumannAlgebra M) (_ : IIOneFactor M)
      (N : Subfactor M), N.index = r := by
  rcases eq_or_ne r ∞ with rfl | hfin
  · refine ⟨(groupVonNeumannAlgebra affine).toStarSubalgebra, inferInstance, inferInstance,
      inferInstance, subgroupSubfactor dyadic, ?_⟩
    have := infinite_quotient_dyadic
    rw [index_subgroupSubfactor, ENat.card_eq_top_of_infinite]
    rfl
  · have h4 : (4 : ℝ) ≤ r.toReal := by
      simpa using (ENNReal.toReal_le_toReal (by norm_num) hfin).2 hr
    have h2 : 2 ≤ Real.sqrt r.toReal := by
      rw [← Real.sqrt_sq (zero_le_two (α := ℝ))]
      exact Real.sqrt_le_sqrt (by linarith)
    have := exists_index_eq_sq (isAdmissible_of_two_le h2) (by linarith)
    rwa [Real.sq_sqrt (by linarith), ENNReal.ofReal_toReal hfin] at this

end Canon.Subfactor
