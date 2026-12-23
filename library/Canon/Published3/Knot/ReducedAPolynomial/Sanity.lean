/-
Tests for the A-polynomial of a knot without the factor of the abelian representations.
-/
import Canon.APolynomial.Sanity
import Canon.Lemmas.APolynomial.Knot
import Canon.Lemmas.Knot.FigureEightAPolynomial
import Canon.Published3.Knot.ReducedAPolynomial

/-!
# Tests for `Published3.IsReducedAPolynomial`

* the polynomial is determined up to sign, has no repeated factor, is not divisible by `l - 1`, and
  exists as soon as the A-polynomial of the knot is not constant;
* isotopic knots have the same one;
* values: `1` for the unknot, `l m⁶ + 1` and `l + m⁶` for the two trefoils, and the polynomial of
  degree two in `l` of the figure-eight knot.
-/

namespace Published3.ReducedAPolynomialSanity

open scoped Manifold
open MvPolynomial

variable {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {A B : MvPolynomial (Fin 2) ℤ}

/-- Two reduced A-polynomials of a knot are equal up to sign. -/
theorem eq_or_eq_neg (hA : IsReducedAPolynomial K A) (hB : IsReducedAPolynomial K B) :
    B = A ∨ B = -A := by
  have h : (X 0 - 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := fun h0 => by
    simpa using congrArg (eval ![0, 0]) h0
  rcases Knot.IsAPolynomial.eq_or_eq_neg hA hB with h1 | h1
  · exact Or.inl (mul_left_cancel₀ h h1)
  · exact Or.inr (mul_left_cancel₀ h (by rw [h1, mul_neg]))

/-- The opposite of a reduced A-polynomial is one too. -/
theorem neg (hA : IsReducedAPolynomial K A) : IsReducedAPolynomial K (-A) := by
  obtain ⟨x, μ, ℓ, hp, h⟩ := hA
  refine ⟨x, μ, ℓ, hp, ?_⟩
  rw [mul_neg]
  exact IsAPolynomial.neg h

/-- A reduced A-polynomial has no repeated factor over the complex numbers. -/
theorem squarefree (hA : IsReducedAPolynomial K A) :
    Squarefree (map (Int.castRingHom ℂ) A) := by
  obtain ⟨x, μ, ℓ, -, -, h, -⟩ := hA
  rw [map_mul] at h
  exact h.squarefree_of_dvd (dvd_mul_left _ _)

/-- The factor of the abelian representations is gone: `l - 1` does not divide a reduced
A-polynomial. -/
theorem not_X_sub_one_dvd (hA : IsReducedAPolynomial K A) :
    ¬(X 0 - 1 : MvPolynomial (Fin 2) ℤ) ∣ A := by
  rintro ⟨C, rfl⟩
  obtain ⟨x, μ, ℓ, -, -, h, -⟩ := hA
  rw [← mul_assoc, map_mul] at h
  have h1 := h.squarefree_of_dvd (dvd_mul_right _ _)
  rw [map_mul] at h1
  have h2 := (h1 _ dvd_rfl).map (eval ![(1 : ℂ), 0])
  simp at h2

/-- A knot whose A-polynomial is not constant has a reduced one: the factor `l - 1` can be divided
out. -/
theorem exists_of_isAPolynomial (hA : Knot.IsAPolynomial K A) (h1 : A ≠ 1) (h2 : A ≠ -1) :
    ∃ B, IsReducedAPolynomial K B ∧ A = (X 0 - 1) * B := by
  obtain h | h | ⟨B, rfl⟩ := hA.eq_one_or_eq_neg_one_or_X_sub_one_dvd
  · exact absurd h h1
  · exact absurd h h2
  · exact ⟨B, hA, rfl⟩

/-- Isotopic knots have the same reduced A-polynomials. -/
theorem iff_of_isotopic (h : K.IsotopicB K') :
    IsReducedAPolynomial K A ↔ IsReducedAPolynomial K' A :=
  h.isAPolynomial_iff

/-- **Value.**  The reduced A-polynomial of the unknot is `1`. -/
theorem greatCircle : IsReducedAPolynomial Knot.SphereTube.greatCircle 1 := by
  rw [IsReducedAPolynomial, mul_one]
  exact Knot.isAPolynomial_greatCircle

/-- **Value.**  The reduced A-polynomial of the right-handed trefoil knot is `l m⁶ + 1`. -/
theorem rightTrefoil :
    IsReducedAPolynomial (Knot.torusKnot 2 3 (by decide)) (X 0 * X 1 ^ 6 + 1) :=
  Knot.isAPolynomial_torusKnot_two_three

/-- **Value.**  The reduced A-polynomial of the left-handed trefoil knot is `l + m⁶`. -/
theorem leftTrefoil : IsReducedAPolynomial (Knot.torusKnot 2 (-3) (by decide)) (X 0 + X 1 ^ 6) :=
  Knot.isAPolynomial_torusKnot_two_neg_three

/-- **Value.**  The reduced A-polynomial of the figure-eight knot is
`m⁴ l² - (m⁸ - m⁶ - 2 m⁴ - m² + 1) l + m⁴`. -/
theorem figureEight : IsReducedAPolynomial Knot.figureEight.toSphere (X 1 ^ 4 * X 0 ^ 2 -
    (X 1 ^ 8 - X 1 ^ 6 - 2 * X 1 ^ 4 - X 1 ^ 2 + 1) * X 0 + X 1 ^ 4) :=
  Knot.isAPolynomial_figureEight_toSphere

/-- **Non-example.**  The A-polynomial `(l - 1) (l m⁶ + 1)` of the right-handed trefoil knot is not
its reduced A-polynomial. -/
theorem not_rightTrefoil_with_factor :
    ¬IsReducedAPolynomial (Knot.torusKnot 2 3 (by decide)) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  fun h => not_X_sub_one_dvd h (dvd_mul_right _ _)

end Published3.ReducedAPolynomialSanity
