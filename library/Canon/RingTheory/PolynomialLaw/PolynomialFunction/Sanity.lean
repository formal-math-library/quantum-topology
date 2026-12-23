import Canon.RingTheory.PolynomialLaw.PolynomialFunction
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.LinearAlgebra.LinearIndependent.Basic

open MvPolynomial

namespace Module.PolynomialFunctionSanity

/-- The evaluation map `v ↦ P(v)` of a polynomial `P` in `m` variables is a polynomial function
on `K^m`: its restriction along any linearly independent family is the linear substitution of
`P`.
Catalogue: nt-def-polynomial-function. -/
theorem isPolynomialFunction_eval {K : Type*} [Field K] {m : ℕ} (P : MvPolynomial (Fin m) K) :
    IsPolynomialFunction (fun v : Fin m → K ↦ eval v P) := by
  intro n e _
  refine ⟨bind₁ (fun j ↦ ∑ i, X i * C (e i j)) P, fun x ↦ ?_⟩
  have h : eval x (bind₁ (fun j ↦ ∑ i, X i * C (e i j)) P) =
      eval (fun j ↦ eval x (∑ i, X i * C (e i j))) P :=
    eval₂Hom_bind₁ _ _ _ _
  rw [h]
  congr 1
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, eval_X, eval_C]

/-- The indicator function of `0` on `ℚ` is not a polynomial function: on the line spanned by `1`
it would be a polynomial vanishing on `ℚ ∖ {0}` with value `1` at `0`.
Catalogue: nt-def-polynomial-function. -/
theorem not_isPolynomialFunction_indicator_zero :
    ¬ IsPolynomialFunction (fun x : ℚ ↦ if x = 0 then (1 : ℚ) else 0) := by
  intro h
  obtain ⟨P, hP⟩ := h 1 ![1] (linearIndependent_unique_iff.mpr (by simp))
  have hX : P * X 0 = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, ← hP x, eval_X, map_zero]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, smul_eq_mul, mul_one]
    split_ifs with hx <;> simp [hx]
  have hP0 : P = 0 := (mul_eq_zero.mp hX).resolve_right (X_ne_zero 0)
  have h0 := hP 0
  simp [hP0] at h0

/-- The homogeneous function `(x, y) ↦ x y` on `K^2` is a homogeneous polynomial function of
degree `2`, although its restrictions to the empty family and to the coordinate lines are `0`.
Catalogue: nt-def-polynomial-function. -/
theorem isHomogeneousPolynomialFunction_mul {K : Type*} [Field K] :
    IsHomogeneousPolynomialFunction (fun v : Fin 2 → K ↦ v 0 * v 1) 2 := by
  intro n e _
  have h1 : ∀ j : Fin 2, (∑ i, X i * C (e i j) : MvPolynomial (Fin n) K).IsHomogeneous 1 :=
    fun j ↦ IsHomogeneous.sum _ _ _ fun i _ ↦ by
      rw [mul_comm]
      exact isHomogeneous_C_mul_X _ _
  refine ⟨(∑ i, X i * C (e i 0)) * (∑ i, X i * C (e i 1)), (h1 0).mul (h1 1), fun x ↦ ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, eval_X, eval_C]

/-- The function `(x, y) ↦ x y` on `K^2` is a polynomial function of degree at most `2`; the
degree is an upper bound, not the exact total degree on each family.
Catalogue: nt-def-polynomial-function. -/
theorem isPolynomialFunctionOfDegreeLE_mul {K : Type*} [Field K] :
    IsPolynomialFunctionOfDegreeLE (fun v : Fin 2 → K ↦ v 0 * v 1) 2 := by
  intro n e he
  obtain ⟨P, hP, hf⟩ := isHomogeneousPolynomialFunction_mul n e he
  exact ⟨P, hP.totalDegree_le, hf⟩

/-- The square `x ↦ x ^ 2` on `ℚ` is not a polynomial function of degree at most `1`.
Catalogue: nt-def-polynomial-function. -/
theorem not_isPolynomialFunctionOfDegreeLE_sq :
    ¬ IsPolynomialFunctionOfDegreeLE (fun x : ℚ ↦ x ^ 2) 1 := by
  intro h
  obtain ⟨P, hdeg, hP⟩ := h 1 ![1] (linearIndependent_unique_iff.mpr (by simp))
  have hP2 : P = X 0 ^ 2 := by
    apply MvPolynomial.funext
    intro x
    rw [← hP x]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, smul_eq_mul, mul_one, map_pow, eval_X]
  rw [hP2, totalDegree_X_pow] at hdeg
  omega

/-- A homogeneous polynomial function of positive degree vanishes at `0` (test the empty family).
Catalogue: nt-def-polynomial-function. -/
theorem apply_zero_of_isHomogeneousPolynomialFunction {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {f : V → K} {d : ℕ} (hf : IsHomogeneousPolynomialFunction f d) (hd : d ≠ 0) :
    f 0 = 0 := by
  obtain ⟨P, hP, hf0⟩ := hf 0 ![] linearIndependent_empty_type
  have h := hf0 0
  rw [Fin.sum_univ_zero] at h
  rw [h, eval_zero, constantCoeff_eq]
  exact hP.coeff_eq_zero (by simpa using hd.symm)

/-- The constant function `1` on any vector space is not a homogeneous polynomial function of
degree `1`, although it is a polynomial function of degree at most `1`.
Catalogue: nt-def-polynomial-function. -/
theorem not_isHomogeneousPolynomialFunction_one {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] : ¬ IsHomogeneousPolynomialFunction (fun _ : V ↦ (1 : K)) 1 := by
  intro h
  exact one_ne_zero (apply_zero_of_isHomogeneousPolynomialFunction h one_ne_zero)

end Module.PolynomialFunctionSanity
