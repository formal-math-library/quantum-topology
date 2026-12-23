/-
Tests for the AJ property of a knot.
-/
import Canon.QHolonomic.AJProperty
import Canon.QHolonomic.MEssentialEquality
import Canon.Lemmas.QHolonomic.AJChoices

/-!
# Tests for `QHolonomic.HasAJProperty`

* Example: every right-handed trefoil has the AJ property; its recurrence polynomial at `t = -1`
  is `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` and its A-polynomial is `(L - 1) (L M ^ 6 + 1)`, each up
  to sign, whichever coloured Jones function, recurrence polynomial and A-polynomial are taken.
* The choices do not matter: if a knot has the property, the equation holds, with some nonzero
  `f`, for every coloured Jones function, every recurrence polynomial and every A-polynomial of
  the knot; isotopic knots have the property together.
* The A-polynomial: the property is the same equation with a full A-polynomial `A` that is
  divisible by `L - 1` in place of `(L - 1) * A₀`; the cofactor `A₀` is not divisible by `L - 1`
  and has no repeated factor.
* The form of the literature: a knot with the property has its recurrence polynomial at `t = -1`
  `M`-essentially equal to its A-polynomial, and the factor `L - 1` divides it; conversely
  `M`-essential equality gives the property when the coefficients of `A₀`, as a polynomial in `L`,
  have no common factor in `M`.
* Failing data: for a right-handed trefoil the equation fails with the A-polynomial
  `(L - 1) (L + M ^ 6)` of the left-handed trefoil, and with `L - 1` alone, the A-polynomial of
  the unknot.
-/

namespace QHolonomic

namespace HasAJProperty

namespace Sanity

open Polynomial

open scoped LaurentPolynomial Manifold

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {J : ℤ → ℤ[T;T⁻¹]} {α : ℤ[T;T⁻¹][X][X]} {A₀ : MvPolynomial (Fin 2) ℤ}

/-- **Example.**  Every right-handed trefoil has the AJ property: its coloured Jones function is
the trefoil sequence, with the recurrence polynomial `trefoilPoly`, whose value at `t = -1` is
`(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)`, and `(L - 1) (L M ^ 6 + 1)` is its A-polynomial. -/
theorem hasAJProperty_of_isotopicB_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere) :
    HasAJProperty K := by
  obtain ⟨h1, h2⟩ := isJonesFunction_trefoilSeq_of_isotopicB_rightTrefoil hK
    (LaurentPolynomial.isUnit_T 1).unit (IsUnit.unit_spec _)
  refine ⟨_, _, MvPolynomial.X 0 * MvPolynomial.X 1 ^ 6 + 1, X ^ 4 - 1, h1, h2,
    isAPolynomial_of_isotopicB_rightTrefoil hK, ?_, ?_⟩
  · have := X_pow_sub_C_ne_zero (R := ℚ) (n := 4) (by norm_num) 1
    rwa [C_1] at this
  · rw [trefoilPoly_map _ _ eval₂_neg_one_unit_mul_self]
    simp [mul_comm]

/-- **The choices do not matter.**  If `K` has the AJ property, then for every coloured Jones
function `J` of `K`, every recurrence polynomial `α` of `J` and every `A₀` such that
`(L - 1) * A₀` is an A-polynomial of `K`, some nonzero `f` gives the equation. -/
theorem exists_eq_mul (h : HasAJProperty K) (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) :
    ∃ f : ℚ[X], f ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        C f * (X - 1) * (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X]) := by
  obtain ⟨J', α', A₀', f, hJ', hα', hA', hf, e⟩ := h
  obtain ⟨c, d, hc, hd, e1, e2⟩ := exists_map_eq_mul_of_isJonesFunction
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1)) hJ hα hA hJ' hα' hA'
  rw [aeval_X_sub_one_mul, aeval_X_sub_one_mul] at e2
  refine ⟨C (d / c) * f, mul_ne_zero (C_ne_zero.mpr (div_ne_zero hd hc)) hf, ?_⟩
  have hc' : (C (C c) : ℚ[X][X]) ≠ 0 := C_ne_zero.mpr (C_ne_zero.mpr hc)
  have hcd : (C (C c) : ℚ[X][X]) * C (C (d / c) * f) = C f * C (C d) := by
    rw [← C_mul, ← C_mul, ← mul_assoc, ← C_mul, mul_div_cancel₀ d hc, mul_comm]
  apply mul_left_cancel₀ hc'
  rw [← e1, e, mul_assoc (C f), e2]
  linear_combination (-((X - 1) * (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X]))) * hcd

/-- Isotopic knots have the AJ property together. -/
theorem hasAJProperty_iff_of_isotopicB (h : K.IsotopicB K') :
    HasAJProperty K ↔ HasAJProperty K' := by
  have key : ∀ {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1},
      K.IsotopicB K' → HasAJProperty K → HasAJProperty K' := by
    rintro K K' h ⟨J, α, A₀, f, ⟨K₀, m, w, hK, hw, rfl⟩, hα, hA, hf, e⟩
    exact ⟨_, α, A₀, f, ⟨K₀, m, w, (Knot.Link.IsotopicB.symm h).trans hK, hw, rfl⟩, hα,
      (Knot.Link.IsotopicB.isAPolynomial_iff h).mp hA, hf, e⟩
  exact ⟨key h, key (Knot.Link.IsotopicB.symm h)⟩

/-- The AJ property with a full A-polynomial: `K` has it exactly when a coloured Jones function
of `K`, a recurrence polynomial `α` of it, an A-polynomial `A` of `K` that is divisible by `L - 1`
and a nonzero `f` satisfy `α(-1, M, L) = f(M) * A(L, M)`. -/
theorem hasAJProperty_iff_exists_isAPolynomial :
    HasAJProperty K ↔
      ∃ (J : ℤ → ℤ[T;T⁻¹]) (α : ℤ[T;T⁻¹][X][X]) (A : MvPolynomial (Fin 2) ℤ) (f : ℚ[X]),
        ColoredJones.IsJonesFunction K J ∧
        IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α ∧
        Knot.IsAPolynomial K A ∧ (MvPolynomial.X 0 - 1) ∣ A ∧ f ≠ 0 ∧
        α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
          C f * (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) := by
  constructor
  · rintro ⟨J, α, A₀, f, hJ, hα, hA, hf, e⟩
    exact ⟨J, α, _, f, hJ, hα, hA, dvd_mul_right _ _, hf, by
      rw [e, aeval_X_sub_one_mul, mul_assoc]⟩
  · rintro ⟨J, α, A, f, hJ, hα, hA, ⟨A₀, rfl⟩, hf, e⟩
    exact ⟨J, α, A₀, f, hJ, hα, hA, hf, by rw [e, aeval_X_sub_one_mul, mul_assoc]⟩

/-- The cofactor `A₀` of an A-polynomial `(L - 1) * A₀` of a knot carries no factor `L - 1` and
has no repeated factor over the complex numbers. -/
theorem not_X_sub_one_dvd_and_squarefree
    (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) :
    ¬ (MvPolynomial.X 0 - 1) ∣ A₀ ∧ Squarefree (MvPolynomial.map (Int.castRingHom ℂ) A₀) := by
  obtain ⟨x, μ, ℓ, -, -, hsq, -⟩ := hA
  have hmap : MvPolynomial.map (Int.castRingHom ℂ) ((MvPolynomial.X 0 - 1) * A₀) =
      (MvPolynomial.X 0 - 1) * MvPolynomial.map (Int.castRingHom ℂ) A₀ := by
    simp
  rw [hmap] at hsq
  refine ⟨?_, hsq.of_mul_right⟩
  rintro ⟨B, rfl⟩
  refine PlaneLocus.irreducible_X_sub_one.not_isUnit (hsq _ ?_)
  rw [map_mul, ← mul_assoc]
  simp

/-- A knot with the AJ property has its recurrence polynomial at `t = -1` `M`-essentially equal
to its A-polynomial, as in the statements of the AJ conjecture, for every coloured Jones
function, recurrence polynomial and A-polynomial. -/
theorem isMEssentiallyEqual (h : HasAJProperty K) (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α)
    {A : MvPolynomial (Fin 2) ℤ} (hA : Knot.IsAPolynomial K A) :
    IsMEssentiallyEqual
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))))
      (MvPolynomial.aeval ![X, C X] A : ℚ[X][X]) := by
  obtain ⟨J', α', A₀', f', hJ', hα', hA', hf', e'⟩ := id h
  obtain ⟨f, hf, e⟩ := exists_eq_mul h hJ hα hA'
  rcases hA'.eq_or_eq_neg hA with rfl | rfl
  · exact ⟨1, f, one_ne_zero, hf, by rw [C_1, one_mul, e, aeval_X_sub_one_mul, mul_assoc]⟩
  · refine ⟨1, -f, one_ne_zero, neg_ne_zero.mpr hf, ?_⟩
    rw [C_1, one_mul, e, C_neg, map_neg, aeval_X_sub_one_mul]
    ring

/-- In a knot with the AJ property the factor `L - 1` divides every recurrence polynomial at
`t = -1`. -/
theorem X_sub_one_dvd (h : HasAJProperty K) (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α) :
    (X - 1 : ℚ[X][X]) ∣
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) := by
  obtain ⟨J', α', A₀', f', hJ', hα', hA', hf', e'⟩ := id h
  obtain ⟨f, hf, e⟩ := exists_eq_mul h hJ hα hA'
  exact ⟨C f * (MvPolynomial.aeval ![X, C X] A₀' : ℚ[X][X]), by rw [e]; ring⟩

/-- Conversely, `M`-essential equality gives the AJ property when the coefficients of `A₀`, as a
polynomial in `L`, have no common factor in `M`: then the quotient by `(L - 1) * A₀` is a
polynomial in `M`. -/
theorem hasAJProperty_of_isMEssentiallyEqual (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀))
    (hprim : (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X]).IsPrimitive)
    (h : IsMEssentiallyEqual
      (α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))))
      ((X - 1) * (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X]))) :
    HasAJProperty K := by
  obtain ⟨a, b, ha, hb, e⟩ := h
  have hp : ((X - 1) * (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X])).IsPrimitive := by
    have h1 : (X - 1 : ℚ[X][X]).IsPrimitive := by
      have := (monic_X_sub_C (1 : ℚ[X])).isPrimitive
      rwa [C_1] at this
    exact h1.mul hprim
  have hdvd : a ∣ b := by
    have h2 := dvd_content_iff_C_dvd.mpr (Dvd.intro _ e)
    rw [content_C_mul, hp.content_eq_one, mul_one] at h2
    exact dvd_normalize_iff.mp h2
  obtain ⟨f, rfl⟩ := hdvd
  have hf : f ≠ 0 := right_ne_zero_of_mul hb
  refine ⟨J, α, A₀, f, hJ, hα, hA, hf, ?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  rw [e, C_mul]
  ring

/-- **The values on the right-handed trefoil.**  For every coloured Jones function of a
right-handed trefoil, every recurrence polynomial `α` of it and every `A₀` with `(L - 1) * A₀` an
A-polynomial: `α` at `t = -1` is `(M ^ 4 - 1) (L - 1) (L M ^ 6 + 1)` and `A₀` is `L M ^ 6 + 1`,
each up to a nonzero constant. -/
theorem exists_eq_of_isotopicB_rightTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere)
    (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α)
    (hA : Knot.IsAPolynomial K ((MvPolynomial.X 0 - 1) * A₀)) :
    ∃ c d : ℚ, c ≠ 0 ∧ d ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        C (C c * (X ^ 4 - 1)) * ((X - 1) * (C (X ^ 6) * X + 1)) ∧
      (MvPolynomial.aeval ![X, C X] A₀ : ℚ[X][X]) = C (C d) * (C (X ^ 6) * X + 1) := by
  obtain ⟨c, d, hc, hd, e1, e2⟩ := exists_map_eval₂_eq_of_isotopicB_rightTrefoil hK hJ hα hA
  refine ⟨c, d, hc, hd, by rw [e1, C_mul]; ring, ?_⟩
  rw [aeval_X_sub_one_mul] at e2
  have h1 : (X - 1 : ℚ[X][X]) ≠ 0 := by
    have := (monic_X_sub_C (1 : ℚ[X])).ne_zero
    rwa [C_1] at this
  apply mul_left_cancel₀ h1
  rw [e2]
  ring

/-- **Failing data.**  For a right-handed trefoil the equation of the AJ property fails with the
polynomial `(L - 1) (L + M ^ 6)`, the A-polynomial of the left-handed trefoil, whatever `f`. -/
theorem not_exists_eq_mul_leftTrefoil (hK : K.IsotopicB Knot.rightTrefoil.toSphere)
    (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α) :
    ¬ ∃ f : ℚ[X], f ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        C f * (X - 1) * (X + C (X ^ 6)) := by
  rintro ⟨f, -, e⟩
  obtain ⟨c, d, hc, -, e1, -⟩ := exists_eq_of_isotopicB_rightTrefoil hK hJ hα
    (isAPolynomial_of_isotopicB_rightTrefoil hK)
  rw [e1] at e
  have h := congrArg (Polynomial.evalEval 2 (-64)) e
  simp only [Polynomial.evalEval, eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_sub,
    eval_one] at h
  norm_num at h
  exact hc h

/-- **Failing data.**  For a right-handed trefoil the equation of the AJ property fails with the
polynomial `L - 1`, the A-polynomial of the unknot, whatever `f`. -/
theorem not_exists_eq_mul_unknot (hK : K.IsotopicB Knot.rightTrefoil.toSphere)
    (hJ : ColoredJones.IsJonesFunction K J)
    (hα : IsRecurrencePolynomial (LaurentPolynomial.isUnit_T 1).unit J α) :
    ¬ ∃ f : ℚ[X], f ≠ 0 ∧
      α.map (mapRingHom (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (-1))) =
        C f * (X - 1) := by
  rintro ⟨f, -, e⟩
  obtain ⟨c, d, hc, -, e1, -⟩ := exists_eq_of_isotopicB_rightTrefoil hK hJ hα
    (isAPolynomial_of_isotopicB_rightTrefoil hK)
  rw [e1] at e
  have h0 := congrArg (Polynomial.evalEval 2 0) e
  have h2 := congrArg (Polynomial.evalEval 2 2) e
  simp only [Polynomial.evalEval, eval_mul, eval_C, eval_X, eval_pow, eval_add, eval_sub,
    eval_one] at h0 h2
  norm_num at h0 h2
  apply hc
  linarith

end Sanity

end HasAJProperty

end QHolonomic
