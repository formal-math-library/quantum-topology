/-
Tests of the curve of the non-abelian characters of a double twist knot.
-/
import Canon.Published3.CharacterVariety.DoubleTwistCurve
import Canon.Published3.CharacterVariety.RileyPolynomial.Sanity
import Canon.Published3.CharacterVariety.TwistKnot
import Canon.Published3.Knot.DoubleTwistGroup.Sanity

/-!
# Tests of the character curve of a double twist knot

* The curves of the knots `J(2, -2)`, `J(2, 2)`, `J(3, 2)` and `J(1, 2)`.
* Exchanging the two bands exchanges the two variables.
* The words and the Riley polynomials of twist knots are special cases.
* Riley's matrices represent the group of `J(k, 2 n)` exactly when the traces of the loops around
  the two bands satisfy the equation.
-/

namespace Published3.DoubleTwistCurveSanity

open Polynomial Matrix
open FreeGroup (of)
open scoped Polynomial.Bivariate
open Published2.RileyForm TwoBridgeGroupSanity DoubleTwistGroupSanity RileyPolynomialSanity

variable {R : Type*} [CommRing R]

/-! ### Values -/

theorem twistPolynomial_two_mul (m j : ℤ) :
    twistPolynomial (2 * m) j = Chebyshev.S ℤ (j - 1) - Chebyshev.S ℤ (j - 2) := by
  rw [twistPolynomial, if_pos (even_two_mul m)]

theorem twistPolynomial_two_mul_add_one (m j : ℤ) :
    twistPolynomial (2 * m + 1) j = Chebyshev.S ℤ (j - 1) := by
  rw [twistPolynomial, if_neg (Int.not_even_two_mul_add_one m)]

/-- The curve of the figure-eight knot `J(2, -2)`. -/
theorem doubleTwistCurve_figureEight :
    doubleTwistCurve 2 (-2) = (C X - 1) * (Y - 1) - 1 := by
  have h : Chebyshev.S ℤ[X] (-3) = -X := by
    simpa using Chebyshev.S_neg_sub_two ℤ[X] 1
  simp [doubleTwistCurve, twistPolynomial, h]
  exact .inl (by ring)

/-- The curve of the trefoil `J(2, 2)` is the diagonal. -/
theorem doubleTwistCurve_trefoil : doubleTwistCurve 2 2 = C X - Y := by
  simp [doubleTwistCurve, twistPolynomial]

/-- The curve of the knot `J(3, 2)`. -/
theorem doubleTwistCurve_three_two : doubleTwistCurve 3 2 = C X - (Y - 1) := by
  have h : ¬ Even (3 : ℤ) := by decide
  simp [doubleTwistCurve, twistPolynomial, h]

/-- The unknot `J(1, 2)` has no non-abelian representations. -/
theorem doubleTwistCurve_one_two : doubleTwistCurve 1 2 = 1 := by
  simp [doubleTwistCurve, twistPolynomial]

/-- Exchanging the two bands exchanges the two variables. -/
theorem swap_doubleTwistCurve (k l : ℤ) :
    Bivariate.swap (doubleTwistCurve k l) = -doubleTwistCurve l k := by
  rw [doubleTwistCurve, doubleTwistCurve, map_sub, map_mul, map_mul, Bivariate.swap_C,
    Bivariate.swap_C, Bivariate.swap_map_C, Bivariate.swap_map_C]
  ring

/-! ### Representations -/

/-- The powers of a matrix of determinant one. -/
theorem coe_zpow (M : SpecialLinearGroup (Fin 2) R) (n : ℤ) :
    ((M ^ n : SpecialLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) =
      (Chebyshev.S R (n - 1)).eval M.1.trace • M.1 -
        (Chebyshev.S R (n - 2)).eval M.1.trace • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← det_fin_two]
    exact M.2
  have hsq : M.1 * M.1 = M.1.trace • M.1 - (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, trace_fin_two, Fin.sum_univ_two] <;>
      grind
  have hinv : (M⁻¹).1 = M.1.trace • (1 : Matrix (Fin 2) (Fin 2) R) - M.1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [trace_fin_two, adjugate_fin_two]
  have hS : ∀ j : ℤ, (Chebyshev.S R (j + 1)).eval M.1.trace =
      M.1.trace * (Chebyshev.S R j).eval M.1.trace - (Chebyshev.S R (j - 1)).eval M.1.trace := by
    intro j
    rw [Chebyshev.S_add_one]
    simp
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [_root_.zpow_add_one, SpecialLinearGroup.coe_mul, ih, sub_mul, smul_mul_assoc, hsq,
      smul_mul_assoc, one_mul]
    have h1 := hS (n - 1)
    rw [sub_add_cancel, show (n : ℤ) - 1 - 1 = n - 2 by ring] at h1
    rw [show (n : ℤ) + 1 - 1 = n by ring, show (n : ℤ) + 1 - 2 = n - 1 by ring, h1]
    module
  | pred n ih =>
    rw [_root_.zpow_sub_one, SpecialLinearGroup.coe_mul, ih, hinv, sub_mul, smul_mul_assoc, mul_sub,
      hsq, smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
    have h1 := hS (-n - 2)
    rw [show -(n : ℤ) - 2 + 1 = -n - 1 by ring, show -(n : ℤ) - 2 - 1 = -n - 1 - 2 by ring] at h1
    rw [show -(n : ℤ) - 1 - 1 = -n - 2 by ring, h1]
    module

theorem coe_wordMatrix_loop (μ : Rˣ) (τ : R) :
    (wordMatrix μ τ (of 1 * (of 0)⁻¹)).1 = !![1, -(μ : R); τ * ((μ⁻¹ : Rˣ) : R), 1 - τ] ∧
      (wordMatrix μ τ ((of 1)⁻¹ * of 0)).1 = !![1, ((μ⁻¹ : Rˣ) : R); -(τ * μ), 1 - τ] := by
  simp only [map_mul, map_inv, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_inv,
    coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of, mul_fin_two]
  refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The trace `2 - τ` of the loop around the first band. -/
theorem trace_loop (μ : Rˣ) (τ : R) : (wordMatrix μ τ (of 1 * (of 0)⁻¹)).1.trace = 2 - τ := by
  rw [(coe_wordMatrix_loop μ τ).1, trace_fin_two]
  simp
  ring

/-- The value of the Riley polynomial is linear in the matrix of the word. -/
private theorem eval_rileyPolynomial_zpow (w : FreeGroup (Fin 2)) (n : ℤ) (μ : Rˣ) (τ : R) :
    (rileyPolynomial (w ^ n) μ).eval τ =
      (Chebyshev.S R (n - 1)).eval (wordMatrix μ τ w).1.trace * (rileyPolynomial w μ).eval τ -
        (Chebyshev.S R (n - 2)).eval (wordMatrix μ τ w).1.trace := by
  rw [eval_rileyPolynomial, eval_rileyPolynomial, map_zpow, coe_zpow]
  simp
  ring

/-- For the double twist knots `J(-2, 2 n)`, which are the twist knots, the words and the Riley
polynomials are the library's. -/
theorem rileyPolynomial_twistKnot (n : ℤ) (μ : Rˣ) (τ : R) :
    doubleTwistWord (-2) = TwistKnot.word ∧
      (rileyPolynomial (doubleTwistWord (-2) ^ n) μ).eval τ =
        TwistKnot.rileyPolynomial n ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) τ := by
  have hw : doubleTwistWord (-2) = TwistKnot.word := by
    rw [show (-2 : ℤ) = 2 * (-1) by rfl, doubleTwistWord_two_mul]
    simp [TwistKnot.word, mul_assoc]
  refine ⟨hw, ?_⟩
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have hM : (wordMatrix μ τ TwistKnot.word).1 = !![(μ : R), 1; 0, ((μ⁻¹ : Rˣ) : R)] *
      !![((μ⁻¹ : Rˣ) : R), 0; -τ, μ] * !![((μ⁻¹ : Rˣ) : R), -1; 0, μ] *
        !![(μ : R), 0; τ, ((μ⁻¹ : Rˣ) : R)] := by
    simp only [TwistKnot.word, map_mul, map_inv, SpecialLinearGroup.coe_mul, neg_zero,
      SpecialLinearGroup.coe_inv, coe_wordMatrix_zero, coe_wordMatrix_one, adjugate_fin_two_of]
  have ht : (wordMatrix μ τ TwistKnot.word).1.trace =
      2 + τ * (τ + ((μ : R) ^ 2 + ((μ⁻¹ : Rˣ) : R) ^ 2) - 2) := by
    rw [hM, trace_fin_two]
    generalize ((μ⁻¹ : Rˣ) : R) = ν at *
    generalize (μ : R) = μ at *
    simp
    grind
  rw [eval_rileyPolynomial_zpow, hw, ht, TwistKnot.rileyPolynomial, Chebyshev.S_eq R n,
    eval_rileyPolynomial, hM]
  generalize ((μ⁻¹ : Rˣ) : R) = ν at *
  generalize (μ : R) = μ at *
  generalize Chebyshev.S R (n - 1) = p at *
  generalize Chebyshev.S R (n - 2) = q at *
  simp
  grind

private theorem key (k : ℤ) (μ : Rˣ) (τ : R) :
    aeval (2 - τ) (twistPolynomial k (k / 2 + 1)) + aeval (2 - τ) (twistPolynomial k (k / 2)) -
        (wordMatrix μ τ (doubleTwistWord k)).1.trace * aeval (2 - τ) (twistPolynomial k (k / 2)) =
      (aeval (2 - τ) (twistPolynomial k (k / 2 + 1)) - aeval (2 - τ) (twistPolynomial k (k / 2))) *
        (rileyPolynomial (doubleTwistWord k) μ).eval τ := by
  have hμ : (μ : R) * ((μ⁻¹ : Rˣ) : R) = 1 := μ.mul_inv
  have hB : (wordMatrix μ τ ((of 1)⁻¹ * of 0)).1.trace = 2 - τ := by
    rw [(coe_wordMatrix_loop μ τ).2, trace_fin_two]
    simp
    ring
  have hS : ∀ m : ℤ, (Chebyshev.S R m).eval (2 - τ) = (2 - τ) *
      (Chebyshev.S R (m - 1)).eval (2 - τ) - (Chebyshev.S R (m - 2)).eval (2 - τ) := by
    intro m
    rw [Chebyshev.S_eq]
    simp
  have hsq : ∀ m : ℤ, (Chebyshev.S R (m - 2)).eval (2 - τ) ^ 2 +
      (Chebyshev.S R (m - 1)).eval (2 - τ) ^ 2 - (2 - τ) * (Chebyshev.S R (m - 2)).eval (2 - τ) *
        (Chebyshev.S R (m - 1)).eval (2 - τ) = 1 := by
    intro m
    have h := congrArg (eval (2 - τ)) (Chebyshev.S_sq_add_S_sq R (m - 2))
    rw [show m - 2 + 1 = m - 1 by ring] at h
    simpa using h
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have h1 := hS m
    have h2 := hsq m
    have h3 : m + 1 - 2 = m - 1 := by ring
    rw [eval_rileyPolynomial, doubleTwistWord_two_mul, map_mul, map_zpow, map_zpow,
      SpecialLinearGroup.coe_mul, coe_zpow, coe_zpow, trace_loop, hB, (coe_wordMatrix_loop μ τ).1,
      (coe_wordMatrix_loop μ τ).2]
    simp only [twistPolynomial_two_mul, map_sub, Chebyshev.aeval_S, add_sub_cancel_right, h1, h3,
      Int.mul_ediv_cancel_left _ (two_ne_zero : (2 : ℤ) ≠ 0)]
    generalize (Chebyshev.S R (m - 1)).eval (2 - τ) = F at *
    generalize (Chebyshev.S R (m - 2)).eval (2 - τ) = E at *
    generalize ((μ⁻¹ : Rˣ) : R) = ν at *
    generalize (μ : R) = μ at *
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    grind
  · have h1 := hS m
    have h2 := hsq m
    have h3 : (2 * m + 1) / 2 = m := by omega
    rw [eval_rileyPolynomial, doubleTwistWord_two_mul_add_one, map_mul, map_mul, map_zpow, map_zpow,
      SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, coe_zpow, coe_zpow, trace_loop, hB,
      (coe_wordMatrix_loop μ τ).1, (coe_wordMatrix_loop μ τ).2, map_mul, SpecialLinearGroup.coe_mul,
      coe_wordMatrix_zero, coe_wordMatrix_one]
    simp only [twistPolynomial_two_mul_add_one, Chebyshev.aeval_S, add_sub_cancel_right, h1, h3]
    generalize (Chebyshev.S R (m - 1)).eval (2 - τ) = F at *
    generalize (Chebyshev.S R (m - 2)).eval (2 - τ) = E at *
    generalize ((μ⁻¹ : Rˣ) : R) = ν at *
    generalize (μ : R) = μ at *
    simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    grind

/-- The equation of the curve is the Riley polynomial, up to a factor that depends on the trace of
the loop around the first band alone. -/
theorem aevalAeval_doubleTwistCurve (k n : ℤ) (μ : Rˣ) (τ : R) :
    aevalAeval (R := ℤ) (2 - τ) (wordMatrix μ τ (doubleTwistWord k)).1.trace
        (doubleTwistCurve k (2 * n)) =
      aeval (2 - τ) (twistPolynomial k (k / 2 + 1) - twistPolynomial k (k / 2)) *
        (rileyPolynomial (doubleTwistWord k ^ n) μ).eval τ := by
  have h := key k μ τ
  have h1 : ∀ (x t : R) (p : ℤ[X]), aevalAeval x t (p.map C : ℤ[X][Y]) = aeval t p := by
    intro x t p
    rw [← Bivariate.swap_C, Bivariate.aevalAeval_swap, aevalAeval_C]
  have h2 : (Chebyshev.S R n).eval (wordMatrix μ τ (doubleTwistWord k)).1.trace =
      (wordMatrix μ τ (doubleTwistWord k)).1.trace * (Chebyshev.S R (n - 1)).eval
        (wordMatrix μ τ (doubleTwistWord k)).1.trace - (Chebyshev.S R (n - 2)).eval
          (wordMatrix μ τ (doubleTwistWord k)).1.trace := by
    rw [Chebyshev.S_eq]
    simp
  rw [eval_rileyPolynomial_zpow, doubleTwistCurve, map_sub, map_mul, map_mul, aevalAeval_C,
    aevalAeval_C, h1, h1, show 2 * n / 2 = n by omega]
  simp only [twistPolynomial_two_mul, map_sub, Chebyshev.aeval_S, add_sub_cancel_right,
    show n + 1 - 2 = n - 1 by ring, h2]
  linear_combination (Chebyshev.S R (n - 1)).eval (wordMatrix μ τ (doubleTwistWord k)).1.trace * h

/-- **The curve of the non-abelian characters**: Riley's matrices satisfy the relation of the group
of `J(k, 2 n)` exactly when the traces of the two loops satisfy the equation, except where the two
polynomials of the first band agree. -/
theorem twoBridgeRelation_iff [IsDomain R] (k n : ℤ) (μ : Rˣ) (τ : R)
    (h : aeval (2 - τ) (twistPolynomial k (k / 2 + 1)) ≠
      aeval (2 - τ) (twistPolynomial k (k / 2))) :
    TwoBridgeRelation (doubleTwistWord k ^ n) (wordMatrix μ τ (of 0)) (wordMatrix μ τ (of 1)) ↔
      aevalAeval (R := ℤ) (wordMatrix μ τ (of 1 * (of 0)⁻¹)).1.trace
        (wordMatrix μ τ (doubleTwistWord k)).1.trace (doubleTwistCurve k (2 * n)) = 0 := by
  rw [relation_iff_isRoot (by rw [turn_zpow, turn_doubleTwistWord]), trace_loop,
    aevalAeval_doubleTwistCurve, map_sub, mul_eq_zero, or_iff_right (sub_ne_zero.2 h), IsRoot.def]

end Published3.DoubleTwistCurveSanity
