/-
Riley's representations of the group of the figure-eight knot.
-/
import Canon.Published2.FigureEightGroup
import Canon.Published2.RileyForm
import Mathlib.Tactic.LinearCombination

/-!
# Riley's representations of the figure-eight knot group

The group of the figure-eight knot has a family of representations by matrices of determinant one,
with the eigenvalue `μ` of a meridian and a root `τ` of the Riley polynomial as parameters.  Over
the complex numbers they contain the holonomies of the hyperbolic structures of the knot complement,
complete or not.

## Main definitions

* `Published2.FigureEightGroup.rileyRepresentation`: the representation with given parameters.
-/

open scoped MatrixGroups

namespace Published2.FigureEightGroup

variable {R : Type*} [CommRing R]

open RileyForm in
private theorem lift_relator {μ : Rˣ} {τ : R} (h : (rileyPolynomial μ).IsRoot τ) :
    ∀ r ∈ ({relator} : Set (FreeGroup (Fin 2))),
      FreeGroup.lift ![firstMeridian μ, secondMeridian μ τ] r = 1 := by
  have hm := μ.mul_inv
  have h0 : τ ^ 2 + (3 - (μ : R) ^ 2 - (μ⁻¹ : Rˣ) ^ 2) * (1 - τ) = 0 := by
    simpa [rileyPolynomial, Polynomial.IsRoot] using h
  have h1 : firstMeridian μ * secondMeridian μ τ * (firstMeridian μ)⁻¹ * secondMeridian μ τ *
      firstMeridian μ = secondMeridian μ τ * firstMeridian μ * (secondMeridian μ τ)⁻¹ *
        firstMeridian μ * secondMeridian μ τ := by
    rw [Matrix.SpecialLinearGroup.ext_iff]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
    simp only [firstMeridian, secondMeridian, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two,
      Fin.forall_fin_two, Matrix.of_apply, Matrix.cons_val]
    generalize (μ : R) = m at *
    generalize ((μ⁻¹ : Rˣ) : R) = n at *
    refine ⟨⟨by ring, ?_⟩, ?_, by ring⟩
    · linear_combination (m ^ 2 - 3 * m * n + n ^ 2 + 3 * τ - 3) * hm - h0
    · linear_combination
        (-m ^ 2 * τ + 3 * m * n * τ - n ^ 2 * τ - 3 * τ ^ 2 + 3 * τ) * hm + τ * h0
  rintro r rfl
  rw [relator, map_mul, map_inv, mul_inv_eq_one]
  simpa only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val] using h1

open RileyForm in
/-- **Riley's representation** `ψ` of the group of the figure-eight knot with the parameters `μ` and
`τ`, where `τ` is a root of the Riley polynomial: the homomorphism to the matrices of determinant
one that sends the generators `a` and `b` to `(μ 1; 0 μ⁻¹)` and `(μ 0; τ μ⁻¹)`.

See more: detcherry-kalfagianni-sikora-small-manifolds p.25
Convention: over any commutative ring, with a unit `μ`; the source has the complex numbers. -/
def rileyRepresentation (μ : Rˣ) (τ : R) (h : (rileyPolynomial μ).IsRoot τ) :
    FigureEightGroup →* SL(2, R) :=
  PresentedGroup.toGroup (f := ![firstMeridian μ, secondMeridian μ τ]) (lift_relator h)

end Published2.FigureEightGroup
