/-
The contragredient Verma modules of the Lie algebra sl(2), by differential operators.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Polynomial.Derivation

/-!
# The contragredient Verma modules of `sl(2)`

The Lie algebra `sl(2)` acts on the projective line by vector fields, hence on the polynomials in
an affine coordinate. This action is one of a family of actions by differential operators of the
first order, one for each highest weight.

## Main definitions

* `Published2.SlTwo.contragredientVerma r`: the action with highest weight `r`.
-/

namespace Published2.SlTwo

open LieAlgebra.SpecialLinear Polynomial

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-- The **contragredient Verma module** of `sl(2)` with highest weight `r`, realised on the
polynomials in one variable `X` by differential operators of the first order. The standard basis
`e`, `h`, `f` of `sl(2)` acts by

* `e ↦ ∂`,
* `h ↦ r - 2 X ∂`,
* `f ↦ r X - X² ∂`.

See more: frenkel-langlands-loop-groups p.145
See more: frenkel-langlands-loop-groups p.149
Convention: the coefficients lie in any commutative ring. -/
noncomputable def contragredientVerma (r : R) : sl (Fin 2) R →ₗ⁅R⁆ Module.End R R[X] where
  toFun A :=
    LinearMap.mulLeft R (C (A.1 0 1) - 2 * C (A.1 0 0) * X - C (A.1 1 0) * X ^ 2) ∘ₗ derivative +
      LinearMap.mulLeft R (C (r * A.1 0 0) + C (r * A.1 1 0) * X)
  map_add' A B := by
    refine LinearMap.ext fun p => ?_
    simp
    ring
  map_smul' c A := by
    refine LinearMap.ext fun p => ?_
    simp [smul_eq_C_mul]
    ring
  map_lie' {A B} := by
    have htr (M : sl (Fin 2) R) : M.1 1 1 = -M.1 0 0 := by
      have h : Matrix.trace M.1 = 0 := M.2
      rw [Matrix.trace_fin_two] at h
      exact eq_neg_of_add_eq_zero_right h
    have h : (⁅A, B⁆ : sl (Fin 2) R).1 = A.1 * B.1 - B.1 * A.1 := rfl
    refine LinearMap.ext fun p => ?_
    simp [h, LieRing.of_associative_ring_bracket, Matrix.mul_apply, Fin.sum_univ_two, htr]
    ring

end Published2.SlTwo
