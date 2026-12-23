import Canon.Published2.RileyGroup
import Canon.Published2.RileyRepresentation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Tests for Riley's representations

The representation is the only homomorphism with the given values at the two meridians.  The
longitude goes to a triangular matrix whose eigenvalues satisfy the equations of the source.  With
the parameters of the complete hyperbolic structure the image is Riley's group.
-/

namespace Published2.RileyRepresentationSanity

open FigureEightGroup RileyForm
open scoped MatrixGroups

variable {R : Type*} [CommRing R] {μ : Rˣ} {τ : R} (h : (rileyPolynomial μ).IsRoot τ)

/-- The first meridian goes to the upper triangular matrix. -/
theorem rileyRepresentation_a : rileyRepresentation μ τ h a = firstMeridian μ :=
  PresentedGroup.toGroup.of _

/-- The second meridian goes to the lower triangular matrix. -/
theorem rileyRepresentation_b : rileyRepresentation μ τ h b = secondMeridian μ τ :=
  PresentedGroup.toGroup.of _

/-- There is no other homomorphism with these values. -/
theorem eq_rileyRepresentation {f : FigureEightGroup →* SL(2, R)} (ha : f a = firstMeridian μ)
    (hb : f b = secondMeridian μ τ) : f = rileyRepresentation μ τ h := by
  refine PresentedGroup.ext fun i => ?_
  fin_cases i
  · exact ha.trans (rileyRepresentation_a h).symm
  · exact hb.trans (rileyRepresentation_b h).symm

/-- The equation of the Riley polynomial. -/
theorem isRoot_iff : (rileyPolynomial μ).IsRoot τ ↔
    τ ^ 2 + (3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2) * (1 - τ) = 0 := by
  simp [rileyPolynomial, Polynomial.IsRoot]

/-- The longitude goes to an upper triangular matrix, with these entries on the diagonal. -/
theorem rileyRepresentation_longitude :
    rileyRepresentation μ τ h longitude 1 0 = 0 ∧
    rileyRepresentation μ τ h longitude 0 0 = (μ : R) ^ 4 + μ ^ 2 * τ - 2 * μ ^ 2 -
      (μ⁻¹ : Rˣ) ^ 2 * τ + (μ⁻¹ : Rˣ) ^ 2 - 1 ∧
    rileyRepresentation μ τ h longitude 1 1 = (μ⁻¹ : Rˣ) ^ 4 + (μ⁻¹ : Rˣ) ^ 2 * τ -
      2 * (μ⁻¹ : Rˣ) ^ 2 - μ ^ 2 * τ + μ ^ 2 - 1 := by
  have hm := μ.mul_inv
  have h0 := isRoot_iff.1 h
  have h1 : rileyRepresentation μ τ h longitude = secondMeridian μ τ * (firstMeridian μ)⁻¹ *
      (secondMeridian μ τ)⁻¹ * firstMeridian μ ^ 2 * (secondMeridian μ τ)⁻¹ *
        (firstMeridian μ)⁻¹ * secondMeridian μ τ := by
    simp only [longitude, map_mul, map_inv, map_pow, rileyRepresentation_a, rileyRepresentation_b]
  rw [h1]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, pow_two]
  simp only [firstMeridian, secondMeridian, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two,
    Matrix.of_apply, Matrix.cons_val]
  generalize (μ : R) = m at *
  generalize ((μ⁻¹ : Rˣ) : R) = n at *
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (-m ^ 3 * τ ^ 2 + 2 * m ^ 2 * n * τ ^ 2 + 2 * m * n ^ 2 * τ ^ 2 -
      3 * m * τ ^ 3 + 3 * m * τ ^ 2 - n ^ 3 * τ ^ 2 - 3 * n * τ ^ 3 + 3 * n * τ ^ 2) * hm +
      (m * τ ^ 2 + n * τ ^ 2) * h0
  · linear_combination (m ^ 3 * n ^ 3 + m ^ 3 * n * τ + m ^ 2 * n ^ 2 - m ^ 2 * τ ^ 2 + m ^ 2 * τ -
      m * n ^ 3 * τ - 2 * m * n * τ ^ 2 + 2 * m * n + n ^ 2 * τ ^ 2 - n ^ 2 * τ + τ ^ 3 -
      2 * τ ^ 2 + 2) * hm + (m ^ 2 * τ + m ^ 2 + τ + 1) * h0
  · linear_combination (m ^ 3 * n ^ 3 - m ^ 3 * n * τ + m ^ 2 * n ^ 2 + m ^ 2 * τ ^ 2 - m ^ 2 * τ +
      m * n ^ 3 * τ - 2 * m * n * τ ^ 2 + 2 * m * n - n ^ 2 * τ ^ 2 + n ^ 2 * τ + τ ^ 3 -
      2 * τ ^ 2 + 2) * hm + (n ^ 2 * τ + n ^ 2 + τ + 1) * h0

/-- The equation between the eigenvalue `λ` of the longitude, the eigenvalue `μ` of the meridian and
the parameter `τ`. -/
theorem longitude_eigenvalue (l : R) (hl : l = rileyRepresentation μ τ h longitude 1 1) :
    τ * (l + (μ : R) ^ 2) = ((μ : R) ^ 2 - 1) * (1 - l) := by
  have hm := μ.mul_inv
  have h0 := isRoot_iff.1 h
  rw [hl, (rileyRepresentation_longitude h).2.2]
  generalize (μ : R) = m at *
  generalize ((μ⁻¹ : Rˣ) : R) = n at *
  linear_combination (m * n ^ 3 + m * n * τ - 2 * m * n + n ^ 2 + τ - 2) * hm + (n ^ 2 - m ^ 2) * h0

/-- The eigenvalues of the longitude and of the meridian satisfy the A-polynomial. -/
theorem aeval_aPolynomial_eq_zero :
    MvPolynomial.aeval ![rileyRepresentation μ τ h longitude 0 0, (μ : R)] aPolynomial = 0 := by
  have hm := μ.mul_inv
  have h0 := isRoot_iff.1 h
  rw [(rileyRepresentation_longitude h).2.1]
  simp only [aPolynomial, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
    MvPolynomial.aeval_X, Matrix.cons_val]
  generalize (μ : R) = m at *
  generalize ((μ⁻¹ : Rˣ) : R) = n at *
  linear_combination (-2 * m ^ 7 * n * τ + 2 * m ^ 7 * n - 2 * m ^ 6 * τ + 2 * m ^ 6 -
    2 * m ^ 5 * n * τ ^ 2 + 5 * m ^ 5 * n * τ - 3 * m ^ 5 * n - 2 * m ^ 4 * τ ^ 2 + 5 * m ^ 4 * τ -
    3 * m ^ 4 + m ^ 3 * n ^ 3 * τ ^ 2 - 2 * m ^ 3 * n ^ 3 * τ + m ^ 3 * n ^ 3 + 2 * m ^ 3 * n * τ -
    2 * m ^ 3 * n + m ^ 2 * n ^ 2 * τ ^ 2 - 2 * m ^ 2 * n ^ 2 * τ + m ^ 2 * n ^ 2 + 2 * m ^ 2 * τ -
    2 * m ^ 2 + m * n * τ ^ 2 - 3 * m * n * τ + 2 * m * n + τ ^ 2 - 3 * τ + 2) * hm +
    (m ^ 8 - 2 * m ^ 4 + 1) * h0

/-- The trace of the commutator of the meridians is `2` only for `τ = 0` and `τ = 2 - μ² - μ⁻²`. -/
theorem trace_commutator : (rileyRepresentation μ τ h (a * b * a⁻¹ * b⁻¹)).val.trace =
    2 + τ * (τ - (2 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2)) := by
  have hm := μ.mul_inv
  simp only [map_mul, map_inv, rileyRepresentation_a, rileyRepresentation_b]
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  simp only [firstMeridian, secondMeridian, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two,
    Matrix.trace_fin_two_of]
  generalize (μ : R) = m at *
  generalize ((μ⁻¹ : Rˣ) : R) = n at *
  linear_combination (2 * m * n + 2 - 2 * τ) * hm

/-- For `μ = 1` and `τ = -σ`, with a primitive cube root of unity `σ`, the parameters of the
complete hyperbolic structure, the image is Riley's group. -/
theorem range_eq_rileyGroup {σ : ℂ} (hσ : IsPrimitiveRoot σ 3) :
    ∃ h : (rileyPolynomial (1 : ℂˣ)).IsRoot (-σ),
      ((QuotientGroup.mk' _).comp (rileyRepresentation 1 (-σ) h)).range =
        RileyGroup.rileyGroup σ := by
  have h1 : σ ^ 2 + σ + 1 = 0 := by
    have := hσ.isRoot_cyclotomic (by norm_num)
    simpa [Polynomial.cyclotomic_three, Polynomial.IsRoot] using this
  have h : (rileyPolynomial (1 : ℂˣ)).IsRoot (-σ) := by
    rw [isRoot_iff]
    simp only [Units.val_one, inv_one]
    linear_combination h1
  have hm : firstMeridian 1 = RileyGroup.meridian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [firstMeridian, RileyGroup.meridian]
  have hs : secondMeridian 1 (-σ) = RileyGroup.secondMeridian σ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [secondMeridian, RileyGroup.secondMeridian]
  have ht : Subgroup.closure {a, b} = (⊤ : Subgroup FigureEightGroup) := by
    refine eq_top_iff.2 ((PresentedGroup.closure_range_of {relator}).ge.trans
      (Subgroup.closure_mono ?_))
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [Or.inl rfl, Or.inr rfl]
  refine ⟨h, ?_⟩
  rw [MonoidHom.range_eq_map, ← ht, MonoidHom.map_closure, Set.image_pair]
  simp only [MonoidHom.comp_apply, rileyRepresentation_a, rileyRepresentation_b, hm, hs]
  rfl

end Published2.RileyRepresentationSanity
