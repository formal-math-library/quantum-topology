import Canon.RepresentationTheory.QuantumGroup.Habiro.PSubmodule
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

namespace PSubmoduleWidening.PPrime

open Polynomial QuantumSl2

/-- The instance: at `v = i` in `ℂ`, `P_2' = 0`, the value that the field's `0⁻¹ = 0` gives. -/
theorem habiroPPrime_I_two :
    habiroPPrime (Units.mk0 Complex.I Complex.I_ne_zero) 2 = 0 := by
  have h0 : balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero) ((2 : ℕ) : ℤ) 2 = 0 := by
    simp [balancedFallingProd, Finset.prod_range_succ, balancedNum, zpow_neg]
  rw [habiroPPrime, h0, inv_zero, C_0, zero_mul]

/-- The source's assumption, as we formalise it, fails in Lean at `v = i` in `ℂ`: `v^{2·2} = 1`, and so `{2}! = 0`. -/
theorem not_regime_I :
    ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) ^ (2 * 2) = 1 ∧
      balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero) 2 2 = 0 := by
  refine ⟨?_, ?_⟩
  · simp
  · simp [balancedFallingProd, Finset.prod_range_succ, balancedNum, zpow_neg]

/-- At `v = i` in `ℂ` the source's identity `{2}! · P_2' = P_2`, as we formalise it, fails in Lean: the left side is `0`
and `P_2` is monic. -/
theorem C_mul_habiroPPrime_I_two_ne :
    C (balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero) 2 2) *
        habiroPPrime (Units.mk0 Complex.I Complex.I_ne_zero) 2 ≠
      habiroP (Units.mk0 Complex.I Complex.I_ne_zero) 2 := by
  rw [habiroPPrime_I_two, mul_zero]
  exact fun h => (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero h.symm

/-- The witness is not degenerate: at `v = i` in `ℂ`, `{1}! = i - i⁻¹ = 2i ≠ 0` and
`P_1' ≠ 0`. -/
theorem habiroPPrime_I_one_ne_zero :
    habiroPPrime (Units.mk0 Complex.I Complex.I_ne_zero) 1 ≠ 0 := by
  have h1 : balancedFallingProd (Units.mk0 Complex.I Complex.I_ne_zero) ((1 : ℕ) : ℤ) 1 ≠ 0 := by
    simp [balancedFallingProd, balancedNum, sub_eq_add_neg, ← two_mul]
  rw [habiroPPrime]
  exact mul_ne_zero (C_ne_zero.2 (inv_ne_zero h1))
    (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _).ne_zero

/-- The printed case given back at `n = 1`: over `ℚ(v)`, modelled as `RatFunc ℚ` with `v = X`,
`{1}! = v - v⁻¹ ≠ 0` and `{1}! · P_1' = P_1`. -/
theorem printed_case_one :
    C (balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) 1 1) *
        habiroPPrime (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) 1 =
      habiroP (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) 1 := by
  have h1 : balancedFallingProd (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero)
      ((1 : ℕ) : ℤ) 1 ≠ 0 := by
    simp only [balancedFallingProd, Finset.prod_range_one, balancedNum, Nat.cast_one,
      CharP.cast_eq_zero, sub_zero, zpow_one, zpow_neg, Units.val_inv_eq_inv_val, Units.val_mk0]
    intro h
    rw [sub_eq_zero] at h
    have hX : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
      nth_rewrite 2 [h]
      exact mul_inv_cancel₀ RatFunc.X_ne_zero
    rw [← RatFunc.algebraMap_X, ← map_mul, ← map_one (algebraMap ℚ[X] (RatFunc ℚ))] at hX
    have hP := congrArg natDegree (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hX)
    rw [← sq, natDegree_X_pow, natDegree_one] at hP
    exact absurd hP (by norm_num)
  rw [habiroPPrime, ← mul_assoc, ← C_mul]
  rw [show ((1 : ℤ)) = ((1 : ℕ) : ℤ) from rfl, mul_inv_cancel₀ h1, C_1, one_mul]

end PSubmoduleWidening.PPrime
