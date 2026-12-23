import Canon.Algebra.LaurentDerivative
import Canon.Lemmas.LaurentPolynomial.Derivative
import Canon.RingTheory.WeylAlgebra.Bernstein
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Principal parts at the origin of the affine line

The left module `R[x, x⁻¹]/R[x]` over the Weyl algebra in one variable: `x` acts by multiplication
and `∂` by differentiation. In characteristic zero it is the delta module at the origin, generated
by the class of `x⁻¹`, which `x` kills.

## Main definitions

* `WeylAlgebra.principalParts`: the module `R[x, x⁻¹]/R[x]` over `R⟨x, ∂⟩`.
-/

noncomputable section

open scoped LaurentPolynomial

universe u

namespace WeylAlgebra

variable (R : Type u) [CommRing R]

/-- The Laurent polynomials without a negative power: the image of `R[x]`. -/
def polynomialPart : Submodule R R[T;T⁻¹] :=
  LinearMap.range (Polynomial.toLaurentAlg (R := R)).toLinearMap

/-- Multiplication by the variable on the Laurent polynomials modulo the polynomials. -/
def principalPartsX : Module.End R (R[T;T⁻¹] ⧸ polynomialPart R) :=
  (polynomialPart R).mapQ (polynomialPart R) (LinearMap.mulLeft R (LaurentPolynomial.T 1)) <| by
    rintro _ ⟨p, rfl⟩
    exact ⟨Polynomial.X * p, by
      simp [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_X]⟩

/-- Differentiation on the Laurent polynomials modulo the polynomials. -/
def principalPartsD : Module.End R (R[T;T⁻¹] ⧸ polynomialPart R) :=
  (polynomialPart R).mapQ (polynomialPart R) LaurentPolynomial.derivative <| by
    rintro _ ⟨p, rfl⟩
    exact ⟨Polynomial.derivative p, by
      simp [Polynomial.toLaurentAlg_apply, LaurentPolynomial.derivative_toLaurent]⟩

/-- The action of `R⟨x, ∂⟩` on `R[x, x⁻¹]/R[x]`. -/
def principalPartsAction :
    WeylAlgebra R (Fin 1) →ₐ[R] Module.End R (R[T;T⁻¹] ⧸ polynomialPart R) :=
  lift (fun _ => principalPartsX R) (fun _ => principalPartsD R)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i j h => absurd (Subsingleton.elim i j) h) fun _ => by
      refine Submodule.linearMap_qext _ (LinearMap.ext fun f => ?_)
      simp only [principalPartsX, principalPartsD, Module.End.mul_apply, LinearMap.add_apply,
        Module.End.one_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply,
        LinearMap.mulLeft_apply]
      rw [← Submodule.Quotient.mk_add, LaurentPolynomial.derivative_mul,
        LaurentPolynomial.derivative_TB, one_smul, sub_self, LaurentPolynomial.T_zero, one_mul,
        add_comm]

/-- The module `R[x, x⁻¹]/R[x]` of principal parts at the origin of the affine line over the
Weyl algebra `R⟨x, ∂⟩`: `x` multiplies and `∂` differentiates representatives. It is the delta
module at the origin when `R` is a field of characteristic zero.

See more: standard textbooks -/
def principalParts : ModuleCat.{u} (WeylAlgebra R (Fin 1)) :=
  letI : Module (WeylAlgebra R (Fin 1)) (R[T;T⁻¹] ⧸ polynomialPart R) :=
    Module.compHom _ (principalPartsAction R).toRingHom
  ModuleCat.of (WeylAlgebra R (Fin 1)) (R[T;T⁻¹] ⧸ polynomialPart R)

/-- The class of a Laurent polynomial in the module of principal parts. -/
def principalPart (f : R[T;T⁻¹]) : principalParts R :=
  Submodule.Quotient.mk (p := polynomialPart R) f

end WeylAlgebra
