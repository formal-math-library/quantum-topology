/-
Tests for multiple polylogarithms of one variable.
-/
import Canon.Lemmas.Links2.Polylogarithm.Multiple
import Canon.NumberTheory.MultipleZeta.Basic
import Canon.Published2.Polylogarithm.Multiple
import Canon.Topology.Knot.Kontsevich.ConfigurationSpace.Polylogarithm
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Tests for `Published2.Polylogarithm`

* The value at `1` is the multiple zeta value, and the series is Goncharov's multiple polylogarithm
  of the library with one variable.
* `Li₁(z) = -log (1 - z)`, so `Li₁(1/2) = log 2`; the first Taylor coefficients of `Li₁,₁`.
* In terms of Taylor coefficients, raising the last exponent by one integrates against `dt / t`, and
  adding a last exponent `1` integrates against `dt / (1 - t)`.
-/

namespace Published2.PolylogarithmSanity

open Finset Published2.Polylogarithm

/-- At `z = 1` the multiple polylogarithm is the multiple zeta value. -/
theorem multiple_one_right (a : List ℕ) : multiple a 1 = (multipleZeta a : ℂ) := by
  unfold multiple multipleZeta
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => by push_cast; rw [one_pow, one_mul]

/-- The series is that of Goncharov's multiple polylogarithm. -/
theorem multiple_eq_multiplePolylog (a : List ℕ) (z : ℂ) :
    multiple a z = Complex.multiplePolylog a.get z := by
  let e : (Fin a.length ↪o ℕ+) ≃ {k : Fin a.length → ℕ // StrictMono k ∧ ∀ i, 0 < k i} :=
    { toFun := fun k => ⟨fun i => k i, fun _ _ h => k.strictMono h, fun i => (k i).pos⟩
      invFun := fun k => OrderEmbedding.ofStrictMono (fun i => ⟨k.1 i, k.2.2 i⟩)
        fun _ _ h => k.2.1 h
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold multiple Complex.multiplePolylog
  rw [← e.tsum_eq]
  exact tsum_congr fun k => by rw [prod_inv_distrib, div_eq_mul_inv]; rfl

/-- The empty list has the value one. -/
theorem multiple_nil (z : ℂ) (hz : ‖z‖ < 1) : multiple [] z = 1 := by
  refine (hasSum_multiple [] hz).unique ?_
  convert hasSum_ite_eq 0 (1 : ℂ) using 2 with m
  rw [coefficient_nil]
  split_ifs with h <;> simp [h]

/-- `Li₁(z) = -log (1 - z)` in the open unit disc. -/
theorem multiple_singleton_one (z : ℂ) (hz : ‖z‖ < 1) : multiple [1] z = -Complex.log (1 - z) := by
  refine (hasSum_multiple [1] hz).unique ?_
  convert Complex.hasSum_taylorSeries_neg_log hz using 2 with m
  rw [← List.nil_append [1], coefficient_concat]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · simp [coefficient_nil, hm, div_eq_mul_inv, mul_comm]

/-- `Li₁(1/2) = log 2`. -/
theorem multiple_singleton_one_half : multiple [1] (1 / 2) = Real.log 2 := by
  rw [multiple_singleton_one _ (by norm_num), show (1 : ℂ) - 1 / 2 = 2⁻¹ by norm_num,
    Complex.log_inv _ (by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_pos.ne), neg_neg]
  simp

/-- The Taylor series of `Li₁,₁` begins `z² / 2 + z³ / 2`. -/
theorem coefficient_one_one : coefficient [1, 1] 1 = 0 ∧ coefficient [1, 1] 2 = 1 / 2 ∧
    coefficient [1, 1] 3 = 1 / 2 := by
  have h1 (m : ℕ) : coefficient [1] m = (m : ℚ)⁻¹ := by
    rw [← List.nil_append [1], coefficient_concat]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [coefficient_nil, hm]
  have h2 (m : ℕ) : coefficient [1, 1] m = (∑ j ∈ range m, (j : ℚ)⁻¹) * (m : ℚ)⁻¹ := by
    rw [show [1, 1] = [1] ++ [1] from rfl, coefficient_concat, pow_one]
    exact congrArg (· * (m : ℚ)⁻¹) (sum_congr rfl fun j _ => h1 j)
  refine ⟨?_, ?_, ?_⟩ <;> rw [h2] <;> norm_num [sum_range_succ]

/-- Raising the last exponent by one integrates the series against `dt / t`. -/
theorem mul_coefficient_succ (a : List ℕ) (s m : ℕ) :
    (m : ℚ) * coefficient (a ++ [s + 1]) m = coefficient (a ++ [s]) m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [coefficient_concat]
  · have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [coefficient_concat, coefficient_concat, pow_succ]
    field_simp

/-- Adding the last exponent one integrates the series against `dt / (1 - t)`. -/
theorem mul_coefficient_one (a : List ℕ) (m : ℕ) :
    ((m + 1 : ℕ) : ℚ) * coefficient (a ++ [1]) (m + 1) = ∑ j ∈ range (m + 1), coefficient a j := by
  have : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast m.succ_ne_zero
  rw [coefficient_concat, pow_one]
  field_simp

end Published2.PolylogarithmSanity
