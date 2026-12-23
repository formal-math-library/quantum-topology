/-
The basis of genus two Macdonald polynomials and its Gaussian operators.
-/
import Canon.DAHA.GenusTwo.Macdonald
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The Macdonald basis of the genus two symmetric polynomials

The genus two Macdonald polynomials of the admissible triples are a basis of the space `H` of genus
two symmetric polynomials.  Each of the three entries of the triples gives an operator on `H` that
is diagonal in this basis, with Gaussian eigenvalues; conjugation by these operators gives the
automorphisms of the genus two spherical DAHA that belong to the Dehn twists along the `A` loops.

## Main definitions

* `Published3.GenusTwoDAHA.IsMacdonaldBasis u w b`: the basis `b` of `H` consists of the genus two
  Macdonald polynomials.
* `Published3.GenusTwoDAHA.gaussianOperator u w k`: the operator `A_{k+1}`.
-/

noncomputable section

open GenusTwoDAHA

namespace Published3.GenusTwoDAHA

variable {K : Type*} [Field K]

/-- The basis `b` of the genus two symmetric polynomials, indexed by the admissible triples, is the
*Macdonald basis* for `q^{1/4} = u` and `t^{1/4} = w`: its member at the triple `j` is the genus two
Macdonald polynomial of `j`.

See more: arthamonov-shakirov-genus-two-generalization p.5
Convention: any field with two units in place of `q^{1/4}` and `t^{1/4}`; where the Macdonald polynomials do not exist or are no basis, outside the source's domain of formal parameters, no basis is the Macdonald basis. -/
def IsMacdonaldBasis (u w : Kˣ)
    (b : Module.Basis {j : Fin 3 → ℤ // IsAdmissible j} K (symmetricPolynomials K)) : Prop :=
  ∃ Ψ : (Fin 3 → ℤ) → RatFun K, IsMacdonaldFamily u w Ψ ∧ ∀ j, (b j : RatFun K) = Ψ j

open Classical in
/-- The *Gaussian operator* `A_{k+1}` on the genus two symmetric polynomials for `q^{1/4} = u` and
`t^{1/4} = w`: the linear map that multiplies the genus two Macdonald polynomial of the triple `j`
by `q ^ (j_k² / 4) t ^ (j_k / 2)`.

See more: arthamonov-shakirov-genus-two-generalization p.8
Convention: any field with two units in place of `q^{1/4}` and `t^{1/4}`; where there is no Macdonald basis, outside the source's domain of formal parameters, the operator is the identity; the entries of a triple are numbered from `0`. -/
def gaussianOperator (u w : Kˣ) (k : Fin 3) :
    symmetricPolynomials K ≃ₗ[K] symmetricPolynomials K :=
  if h : ∃ b, IsMacdonaldBasis u w b then
    h.choose.equiv (h.choose.unitsSMul fun j => u ^ (j.1 k * j.1 k) * w ^ (2 * j.1 k))
      (Equiv.refl _)
  else LinearEquiv.refl K _

end Published3.GenusTwoDAHA
