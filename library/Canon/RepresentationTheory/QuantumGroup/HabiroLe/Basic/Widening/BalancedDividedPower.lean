import Canon.RepresentationTheory.QuantumGroup.HabiroLe.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Field.ZMod

namespace QuantumGroup.HabiroLeWidening.BalancedDividedPower

open Polynomial

/-- At `d = 0` (here `v = 2` over `ℚ`, `n = 2`) the balanced divided power is the classical
divided power: `X^(2) = X² / 2` in `ℚ[X]`.
Catalogue: qt-def-generic-balanced-divided-power. -/
theorem balancedDividedPower_d_zero :
    balancedDividedPower (Units.mk0 (2 : ℚ) two_ne_zero) 0 (X : ℚ[X]) 2 =
      (2 : ℚ)⁻¹ • (X : ℚ[X]) ^ 2 := by
  simp [balancedDividedPower, balancedFactorial, balancedInt, Finset.prod_range_succ]
  norm_num

/-- The exponent `d = 0` is no symmetriser of the source: `d_γ ∈ {1, 2, 3}`.
Catalogue: qt-def-generic-balanced-divided-power. -/
theorem zero_not_mem_symmetrisers : (0 : ℤ) ∉ ({1, 2, 3} : Set ℤ) := by
  simp

/-- Over `ZMod 2` at `v = 1`, `d = 1`: the balanced factorial `[2]! = [1][2] = 1 · 2` is `0`.
Catalogue: qt-def-generic-balanced-divided-power. -/
theorem balancedFactorial_zmod2_one :
    balancedFactorial ((1 : (ZMod 2)ˣ) ^ (1 : ℤ)) 2 = 0 := by
  simp [balancedFactorial, balancedInt, Finset.prod_range_succ]
  rfl

/-- Over `ZMod 2` at `v = 1`, `d = 1`: `X^(2) = 0` in `(ZMod 2)[X]`, though `X² ≠ 0`.
Catalogue: qt-def-generic-balanced-divided-power. -/
theorem balancedDividedPower_zmod2_eq_zero :
    balancedDividedPower (1 : (ZMod 2)ˣ) 1 (X : (ZMod 2)[X]) 2 = 0 ∧
      (X : (ZMod 2)[X]) ^ 2 ≠ 0 := by
  refine ⟨?_, pow_ne_zero 2 X_ne_zero⟩
  rw [balancedDividedPower, balancedFactorial_zmod2_one, inv_zero, zero_smul]

/-- There is no ring map `ℂ → ZMod 2`: the field of the second instance is no `ℂ(v)`.
Catalogue: qt-def-generic-balanced-divided-power. -/
theorem isEmpty_ringHom_complex_zmod2 : IsEmpty (ℂ →+* ZMod 2) := by
  refine ⟨fun f => ?_⟩
  have h : f 2 * f 2⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ two_ne_zero, map_one]
  rw [map_ofNat, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, zero_mul] at h
  exact absurd h (by decide)

/-- The probe: at `d = 0`, outside the source's symmetrisers `{1, 2, 3}`, the formula gives the
classical `X² / 2` over `ℚ`; at `v = 1` over `ZMod 2`, where no ring map from `ℂ` exists, it gives
`X^(2) = 0`.
Catalogue: qt-def-generic-balanced-divided-power. -/
theorem widening_probe :
    balancedDividedPower (Units.mk0 (2 : ℚ) two_ne_zero) 0 (X : ℚ[X]) 2 =
      (2 : ℚ)⁻¹ • (X : ℚ[X]) ^ 2 ∧ (0 : ℤ) ∉ ({1, 2, 3} : Set ℤ) ∧
    balancedDividedPower (1 : (ZMod 2)ˣ) 1 (X : (ZMod 2)[X]) 2 = 0 ∧
      IsEmpty (ℂ →+* ZMod 2) :=
  ⟨balancedDividedPower_d_zero, zero_not_mem_symmetrisers,
    balancedDividedPower_zmod2_eq_zero.1, isEmpty_ringHom_complex_zmod2⟩

end QuantumGroup.HabiroLeWidening.BalancedDividedPower
