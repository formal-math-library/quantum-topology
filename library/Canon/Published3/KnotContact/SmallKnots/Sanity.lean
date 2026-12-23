/-
Tests for the augmentation polynomials of small knots.
-/
import Canon.Lemmas.KnotContact.FigureEightAugmentation
import Canon.Lemmas.KnotContact.TrefoilAugmentation
import Canon.Lemmas.KnotContact.UnknotAugmentation
import Canon.Lemmas.Links3.Knot.FigureEightMirrorCurve
import Canon.Published2.FigureEightGroup
import Canon.Published3.KnotContact.SmallKnots

/-!
# Tests for the augmentation polynomials of small knots
-/

namespace Published3

namespace SmallKnotsSanity

open MvPolynomial KnotContact

/-- The polynomial `U - λ - μ + λ μ V` cuts out the augmentation variety of the unknot, the closure
of one strand. -/
theorem isAugmentationPolynomial_unknot :
    IsAugmentationPolynomial 1 [] (unknotAugmentation ℤ) :=
  isAugmentationPolynomial_one

private theorem cutsOut_neg {k : ℕ} {A : MvPolynomial (Fin k) ℤ} {d : ℕ} {S : Set (Fin k → ℂ)}
    (h : CutsOut A d S) : CutsOut (-A) d S := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun d hd => h1 d (dvd_neg.1 hd), ?_, fun i hi => h3 i (dvd_neg.1 hi), ?_⟩
  · rw [map_neg]
    exact h2.squarefree_of_dvd (neg_dvd.2 dvd_rfl)
  · rw [map_neg, Ideal.span_singleton_neg, h4]

/-- The polynomial of the trefoil cuts out the augmentation variety of the right-handed trefoil, the
closure of `σ³`. -/
theorem isAugmentationPolynomial_trefoil :
    IsAugmentationPolynomial 2 [(0, true), (0, true), (0, true)] (trefoilAugmentation ℤ) := by
  have e : trefoilAugmentation ℤ = -trefoilPoly ℤ := by
    simp only [trefoilAugmentation, trefoilPoly]
    ring
  rw [e]
  exact ⟨isAugmentationPolynomial_trefoilWord.1, cutsOut_neg isAugmentationPolynomial_trefoilWord.2⟩

/-- The polynomial of the figure-eight knot cuts out the slice `U = 1` of the augmentation variety
of the closure of `σ₁ σ₂⁻¹ σ₁ σ₂⁻¹`. -/
theorem isSlicedAugmentationPolynomial_figureEight :
    IsSlicedAugmentationPolynomial 3 [(0, true), (1, false), (0, true), (1, false)]
      (figureEightAugmentation ℤ) := by
  have e : figureEightAugmentation ℤ = -figureEightPoly ℤ := by
    simp only [figureEightAugmentation, figureEightPoly]
    ring
  rw [e]
  exact ⟨isSlicedAugmentationPolynomial_figureEightWord.1,
    cutsOut_neg isSlicedAugmentationPolynomial_figureEightWord.2⟩

/-- The polynomial of the trefoil is not one of the unknot. -/
theorem not_isAugmentationPolynomial_trefoil :
    ¬ IsAugmentationPolynomial 1 [] (trefoilAugmentation ℤ) := fun h => by
  rcases eq_unknotPoly_or_eq_neg h with e | e <;>
    · have := congrArg (eval (![2, 3, 5, 7] : Fin 4 → ℤ)) e
      norm_num [unknotPoly, trefoilAugmentation, Matrix.cons_val_two, Matrix.cons_val_three] at this

/-- The value of the polynomial of the unknot at `λ = 2`, `μ = 3`, `U = 5`, `V = 7`. -/
theorem eval_unknot_value : eval ![2, 3, 5, 7] (unknotAugmentation ℤ) = 42 := by
  simp [unknotAugmentation]

/-- The value of the polynomial of the trefoil at `λ = 2`, `μ = 3`, `U = 5`, `V = 7`. -/
theorem eval_trefoil_value : eval ![2, 3, 5, 7] (trefoilAugmentation ℤ) = -116570 := by
  simp [trefoilAugmentation]

/-- The value of the polynomial of the figure-eight knot at `λ = 2`, `μ = 3`, `V = 5`. -/
theorem eval_figureEight_value : eval ![2, 3, 5] (figureEightAugmentation ℤ) = -37218 := by
  simp [figureEightAugmentation]

variable {R : Type*} [CommRing R]

/-- At `V = 1` the unknot has the curve `Q - λ - μ + λ μ` of Aganagic, Ekholm, Ng and Vafa. -/
theorem eval_unknot_three (l m Q : R) :
    eval ![l, m, Q, 1] (unknotAugmentation R) = Q - l - m + l * m := by
  simp [unknotAugmentation, Matrix.cons_val_three]

/-- At `V = 1` the trefoil has the polynomial that Aganagic, Ekholm, Ng and Vafa print on p. 36. -/
theorem eval_trefoil_three (l m Q : R) :
    eval ![l, m, Q, 1] (trefoilAugmentation R) =
      Q ^ 3 - Q ^ 3 * l - Q ^ 2 * m + Q ^ 2 * l * m - 2 * Q * l * m ^ 2 + 2 * Q ^ 2 * l * m ^ 2 +
        Q * l * m ^ 3 - l ^ 2 * m ^ 3 - Q * l * m ^ 4 + l ^ 2 * m ^ 4 := by
  simp [trefoilAugmentation, Matrix.cons_val_three]

/-- The two polynomials are homogeneous, of the degrees `1` and `3`, when `λ`, `μ`, `U` have the
weight `1` and `V` has the weight `-1`. -/
theorem eval_homogeneous (t l m U V : R) :
    eval ![t * l, t * m, t * U, V] (unknotAugmentation R) =
        t * eval ![l, m, U, t * V] (unknotAugmentation R) ∧
      eval ![t * l, t * m, t * U, V] (trefoilAugmentation R) =
        t ^ 3 * eval ![l, m, U, t * V] (trefoilAugmentation R) := by
  constructor <;> simp [unknotAugmentation, trefoilAugmentation, Matrix.cons_val_three] <;> ring

/-- At `U = V = 1` the three polynomials are divisible by `(λ - 1) (μ - 1)`, and the quotient is the
factor of the A-polynomial of the knot that comes from irreducible representations. -/
theorem eval_one (l m : R) :
    eval ![l, m, 1, 1] (unknotAugmentation R) = (l - 1) * (m - 1) ∧
      eval ![l, m, 1, 1] (trefoilAugmentation R) = (l - 1) * (m - 1) * (l * m ^ 3 + 1) ∧
      eval ![l, m, 1] (figureEightAugmentation R) =
        (l - 1) * (m - 1) * (l * (1 - m - 2 * m ^ 2 - m ^ 3 + m ^ 4) - m ^ 2 - l ^ 2 * m ^ 2) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [unknotAugmentation, trefoilAugmentation, figureEightAugmentation,
      Matrix.cons_val_three] <;> ring

/-- At `V = 1` and `μ = m²` the polynomial of the figure-eight knot is the A-polynomial of the knot
up to the sign and the factors `λ - 1` and `μ - 1`. -/
theorem eval_figureEight_aPolynomial (l m : R) :
    eval ![l, m ^ 2, 1] (figureEightAugmentation R) =
      -((l - 1) * (m ^ 2 - 1) * aeval ![l, m] Published2.FigureEightGroup.aPolynomial) := by
  simp [figureEightAugmentation, Published2.FigureEightGroup.aPolynomial]
  ring

/-- The curve that Aganagic and Vafa print for the figure-eight knot on p. 14, in the variables `α`
and `β`, is this polynomial at `λ = 1 / (α Q)`, `μ = β`, `V = Q` up to a monomial. -/
theorem eval_figureEight (α β Q l : R) (h : l * (α * Q) = 1) :
    α ^ 3 * Q * eval ![l, β, Q] (figureEightAugmentation R) =
      (β ^ 2 - Q * β ^ 3) + (-1 + 2 * β - 2 * Q ^ 2 * β ^ 4 + Q ^ 2 * β ^ 5) * α +
        (1 - 2 * Q * β + 2 * Q ^ 2 * β ^ 4 - Q ^ 3 * β ^ 5) * α ^ 2 +
        (-Q ^ 2 * β ^ 2 + Q ^ 2 * β ^ 3) * α ^ 3 := by
  simp only [figureEightAugmentation, map_add, map_mul, map_sub, map_pow, map_neg, map_one,
    map_ofNat, eval_X, Matrix.cons_val]
  linear_combination ((β ^ 2 - Q * β ^ 3) * ((l * (α * Q)) ^ 2 + l * (α * Q) + 1) +
    (-1 + 2 * β - 2 * Q ^ 2 * β ^ 4 + Q ^ 2 * β ^ 5) * α * (l * (α * Q) + 1) +
    (1 - 2 * Q * β + 2 * Q ^ 2 * β ^ 4 - Q ^ 3 * β ^ 5) * α ^ 2) * h

/-- The polynomial of the figure-eight knot is its mirror curve in other variables, up to a
monomial. -/
theorem eval_figureEight_figureEightCurve {R : Type*} [CommRing R] {α l V : R}
    (h : α * (l * V) = 1) (m : R) :
    MvPolynomial.eval ![l, m, V] (figureEightAugmentation R) = l ^ 3 * V ^ 2 *
      ((Published2.SymmetricHomfly.figureEightCurve V).eval (Polynomial.C α)).eval m :=
  eval_figureEightAugmentation h m

end SmallKnotsSanity

end Published3
