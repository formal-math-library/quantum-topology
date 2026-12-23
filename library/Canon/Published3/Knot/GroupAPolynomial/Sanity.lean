/-
Tests for the A-polynomial of a group with two elements.
-/
import Canon.Lemmas.APolynomial.Basic
import Canon.Lemmas.APolynomial.Examples
import Canon.Lemmas.APolynomial.FigureEight
import Canon.Published3.Knot.GroupAPolynomial

/-!
# Tests for `Published3.IsGroupAPolynomial`

* every group with two elements has an A-polynomial, unique up to sign; isomorphisms preserve it;
  the A-polynomials of a knot are those of its group with a peripheral pair;
* values: `l - 1` for the unknot, `(l - 1) (l m ^ 6 + 1)` for the trefoil, that of the figure-eight
  knot, and `1` for `ℤ²` with its two generators;
* non-examples: a multiple, a factor, and the polynomial of the mirror image.
-/

namespace Published3.GroupAPolynomialSanity

open MvPolynomial APolynomial PlaneLocus SL2Triangular
open scoped Manifold

variable {G : Type*} [Group G]

/-- Every group with two elements has an A-polynomial, unique up to sign. -/
theorem exists_forall_iff (ℓ μ : G) : ∃ A : MvPolynomial (Fin 2) ℤ, IsGroupAPolynomial G ℓ μ A ∧
    ∀ B, IsGroupAPolynomial G ℓ μ B ↔ B = A ∨ B = -A := by
  obtain ⟨A, hA⟩ := IsAPolynomial.exists_polynomial ℓ μ
  refine ⟨A, hA, fun B => ⟨fun hB => eq_or_eq_neg_of_isAPolynomial hA hB, ?_⟩⟩
  rintro (rfl | rfl)
  · exact hA
  · refine ⟨fun d hd => hA.1 d ((dvd_neg).1 hd), ?_, ?_⟩
    · rw [map_neg]
      exact fun y hy => hA.2.1 y ((dvd_neg).1 hy)
    · rw [map_neg, Ideal.span_singleton_neg]
      exact hA.2.2

/-- Isomorphisms of groups preserve the A-polynomials. -/
theorem mulEquiv_iff {H : Type*} [Group H] (φ : G ≃* H) (ℓ μ : G) (A : MvPolynomial (Fin 2) ℤ) :
    IsGroupAPolynomial H (φ ℓ) (φ μ) A ↔ IsGroupAPolynomial G ℓ μ A :=
  IsAPolynomial.mulEquiv_iff φ

/-- The A-polynomials of a knot are those of its group with the longitude and a meridian. -/
theorem knot_iff (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (A : MvPolynomial (Fin 2) ℤ) : Knot.IsAPolynomial K A ↔
      ∃ (x : K.complement) (μ ℓ : FundamentalGroup K.complement x), Knot.IsPeripheralPair K μ ℓ ∧
        IsGroupAPolynomial (FundamentalGroup K.complement x) ℓ μ A :=
  Iff.rfl

/-- **Value.**  The group of the unknot. -/
theorem unknot :
    IsGroupAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) (X 0 - 1) := by
  have h : eigenvalueSet (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) = {x | x 0 = 1 ∧ x 1 ≠ 0} :=
    Set.ext exists_hom_int_iff
  refine ⟨fun d hd => isUnit_of_C_dvd_X_sub_one hd, ?_, ?_⟩
  · rw [map_X_sub_one]
    exact squarefree_X_sub_one
  · rw [map_X_sub_one, deformationVariety, h, purePart_one_puncturedLine]

/-- **Value.**  The group `⟨x, y | x ^ 2 = y ^ 3⟩` of the trefoil knot. -/
theorem trefoil :
    IsGroupAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) ((X 0 - 1) * (X 0 * X 1 ^ 6 + 1)) :=
  isAPolynomial_of_eigenvalueSet_eq_trefoil (Set.ext TrefoilPresentation.exists_hom_iff)

/-- **Value.**  The group `⟨a, b | a⁻¹ b a b⁻¹ a b = b a⁻¹ b a⟩` of the figure-eight knot. -/
theorem figureEight :
    IsGroupAPolynomial
      (PresentedGroup ({(FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0 *
        (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 *
        (FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * FreeGroup.of 1 * FreeGroup.of 0)⁻¹} :
        Set (FreeGroup (Fin 2))))
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0 * PresentedGroup.of 1 *
        (PresentedGroup.of 0)⁻¹ * (PresentedGroup.of 0)⁻¹ * PresentedGroup.of 1 *
        PresentedGroup.of 0 * (PresentedGroup.of 1)⁻¹)
      (PresentedGroup.of 0)
      ((X 0 - 1) * (X 1 ^ 4 + X 0 * (-1 + X 1 ^ 2 + 2 * X 1 ^ 4 + X 1 ^ 6 - X 1 ^ 8) +
        X 0 ^ 2 * X 1 ^ 4)) :=
  isAPolynomial_of_eigenvalueSet_eq_figureEight (Set.ext FigureEightPresentation.exists_hom_iff)

/-- **Value.**  The group of the torus with its two generators: the pairs fill the plane, which has
no one-dimensional component. -/
theorem torus :
    IsGroupAPolynomial (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) 1 := by
  have h : eigenvalueSet (Multiplicative ℤ × Multiplicative ℤ) (Multiplicative.ofAdd 1, 1)
      (1, Multiplicative.ofAdd 1) = {x | x 0 ≠ 0 ∧ x 1 ≠ 0} := Set.ext exists_hom_int_prod_int_iff
  refine ⟨fun d hd => ?_, ?_, ?_⟩
  · have h1 := (C_dvd_iff_dvd_coeff d 1).1 hd 0
    rw [coeff_zero_one] at h1
    exact isUnit_of_dvd_one h1
  · rw [map_one]
    exact squarefree_one
  · rw [map_one, deformationVariety, h, purePart_one_torus, zeroLocus_span_one]

/-- **Non-example.**  The square of `l - 1` has a repeated factor. -/
theorem not_unknot_sq :
    ¬ IsGroupAPolynomial (Multiplicative ℤ) 1 (Multiplicative.ofAdd 1) ((X 0 - 1) ^ 2) := by
  intro h
  rcases eq_or_eq_neg_of_isAPolynomial unknot h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- **Non-example.**  The factor `l m ^ 6 + 1` alone is no A-polynomial of the trefoil group. -/
theorem not_trefoil_factor :
    ¬ IsGroupAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) (X 0 * X 1 ^ 6 + 1) := by
  intro h
  rcases eq_or_eq_neg_of_isAPolynomial trefoil h with h1 | h1
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 1]) h1
    norm_num at h2

/-- **Non-example.**  The polynomial `(l - 1) (l + m ^ 6)` belongs to the mirror image, for which
the meridian is inverted. -/
theorem not_trefoil_mirror :
    ¬ IsGroupAPolynomial
      (PresentedGroup ({FreeGroup.of 0 ^ 2 * (FreeGroup.of 1 ^ 3)⁻¹} : Set (FreeGroup (Fin 2))))
      (PresentedGroup.of 0 ^ 2 * ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0)⁻¹ ^ 6)
      ((PresentedGroup.of 1)⁻¹ * PresentedGroup.of 0) ((X 0 - 1) * (X 0 + X 1 ^ 6)) := by
  intro h
  rcases eq_or_eq_neg_of_isAPolynomial trefoil h with h1 | h1
  · have h2 := congrArg (eval ![3, 2]) h1
    norm_num at h2
  · have h2 := congrArg (eval ![3, 2]) h1
    norm_num at h2

end Published3.GroupAPolynomialSanity
