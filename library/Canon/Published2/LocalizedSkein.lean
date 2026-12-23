/-
The localized skein module of a knot complement.
-/
import Canon.Skein.LocalizedSkein

/-!
# The localized skein module of a knot complement

Let `S` be the Kauffman bracket skein module of the complement of a knot in the 3-sphere over
`ℂ[t^±1]`.  Adding a meridian of the knot makes it a module over the ring of polynomials in one
variable, which the meridian identifies with the symmetric Laurent polynomials in `M`.  The
extension of this module to the local ring `D̄`, the localization of `ℂ[t^±1, M^±1]` at the prime
ideal of `1 + t`, is the localized skein module.

## Main definitions

* `Published2.LocalizedSkein.LocalizedSkeinModule K`: the localized skein module of the complement
  of the knot `K`, a module over `Skein.LocalCoefficientRing`.
-/

open scoped Manifold TensorProduct
open Metric LaurentPolynomial Skein

noncomputable section

namespace Published2.LocalizedSkein

/-- The **localized skein module** `S̄ = S ⊗ D̄` of the complement `X` of a knot `K` in the
3-sphere. It is a module over the local ring `D̄`, the localization of `D = ℂ[t^±1, M^±1]` at
`1 + t` (`Skein.LocalCoefficientRing`).

Here `S` is the Kauffman bracket skein module of `X` over `ℂ[t^±1]` at the parameter `t`.  It is a
module over the polynomials in a variable `x` with coefficients in `ℂ[t^±1]`, on which `x` acts as
the meridian of the boundary torus (`Skein.meridianOperator`).  The tensor product is taken over
this ring of polynomials, which maps to `D̄` by `x ↦ -(M + M⁻¹)` (`Skein.meridianHom`).

See more: le-tran-aj-conjecture p.10
Convention: the tensor product is over the polynomials in the meridian `-(M + M⁻¹)`, which are the symmetric Laurent polynomials `D^σ` of the source, and has the factor `D̄` on the left; the open complement with the orientation of the 3-sphere stands for the knot exterior, which has the same framed links. -/
def LocalizedSkeinModule (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Type :=
  letI : Algebra (Polynomial (LaurentPolynomial ℂ)) LocalCoefficientRing := meridianHom.toAlgebra
  LocalCoefficientRing ⊗[Polynomial (LaurentPolynomial ℂ)]
    Module.AEval' (meridianOperator K ((Manifold.sphereOrientation 3).restrictOpens K.complement)
      (LaurentPolynomial ℂ) (isUnit_T (R := ℂ) 1).unit)
deriving AddCommMonoid, Module LocalCoefficientRing

end Published2.LocalizedSkein
