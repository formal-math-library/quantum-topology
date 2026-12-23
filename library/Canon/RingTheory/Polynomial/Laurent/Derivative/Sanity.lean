import Canon.RingTheory.Polynomial.Laurent.Derivative
import Mathlib.Algebra.Polynomial.Derivative

noncomputable section

namespace LaurentDerivativeTests

open LaurentPolynomial
open scoped LaurentPolynomial

/-- A negative power is differentiated, not dropped: `d/dt t⁻¹ = -t⁻²`. -/
theorem derivative_T_neg_one : derivative (T (-1) : ℤ[T;T⁻¹]) = -T (-2) := by
  rw [derivative_T]
  norm_num

/-- The trefoil's symmetrised Alexander polynomial `∆ = t - 1 + t⁻¹` has `∆''(1) = 2`, so
`½∆''(1) = 1`, the step of Casson's formula along the trefoil. -/
theorem trefoil_secondDerivative_at_one :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative (T 1 - T 0 + T (-1) : ℤ[T;T⁻¹]))) = 2 := by
  simp only [map_add, map_sub, map_zsmul, derivative_T, eval₂_T, one_zpow, Units.val_one]
  norm_num

/-- The figure-eight knot's symmetrised Alexander polynomial `∆ = -t + 3 - t⁻¹` has
`∆''(1) = -2`, so `½∆''(1) = -1`. -/
theorem figureEight_secondDerivative_at_one :
    eval₂ (RingHom.id ℤ) 1
      (derivative (derivative (-T 1 + 3 • T 0 - T (-1) : ℤ[T;T⁻¹]))) = -2 := by
  simp only [map_add, map_sub, map_neg, map_nsmul, map_zsmul, derivative_T, eval₂_T, one_zpow,
    Units.val_one]
  norm_num

/-- The representative `t³ - t² + t = t² ∆` of the trefoil's class has `∆''(1) = 4`, not `2`:
`∆''(1)` depends on the representative of `∆` up to units, so the surgery formula needs its
normalisation. -/
theorem shiftedTrefoil_secondDerivative_at_one :
    eval₂ (RingHom.id ℤ) 1 (derivative (derivative (T 3 - T 2 + T 1 : ℤ[T;T⁻¹]))) = 4 := by
  simp only [map_add, map_sub, map_zsmul, derivative_T, eval₂_T, one_zpow, Units.val_one]
  norm_num

/-- On polynomials the derivative is Mathlib's: `d/dt` commutes with `R[X] → R[T;T⁻¹]`. -/
theorem derivative_toLaurent {R : Type*} [CommRing R] (p : Polynomial R) :
    derivative (Polynomial.toLaurent p) = Polynomial.toLaurent (Polynomial.derivative p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add]
  | monomial n a =>
    rw [Polynomial.toLaurent_C_mul_T, Polynomial.derivative_monomial,
      Polynomial.toLaurent_C_mul_T, ← single_eq_C_mul_T, ← single_eq_C_mul_T, derivative_single]
    rcases n with _ | k
    · simp
    · congr 1
      · push_cast
        ring
      · rw [zsmul_eq_mul, mul_comm]
        push_cast
        ring

/-- The product rule `(f g)' = f' g + f g'`, over any ring of coefficients. -/
theorem derivative_mul {R : Type*} [Ring R] (f g : R[T;T⁻¹]) :
    derivative (f * g) = derivative f * g + f * derivative g := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ =>
    simp only [add_mul, map_add, h₁, h₂]
    abel
  | single m a =>
    induction g using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ =>
      simp only [mul_add, map_add, h₁, h₂]
      abel
    | single n b =>
      rw [AddMonoidAlgebra.single_mul_single, derivative_single, derivative_single,
        derivative_single, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        show m - 1 + n = m + n - 1 by ring, show m + (n - 1) = m + n - 1 by ring,
        ← AddMonoidAlgebra.single_add, add_zsmul, smul_mul_assoc, mul_smul_comm]

end LaurentDerivativeTests
