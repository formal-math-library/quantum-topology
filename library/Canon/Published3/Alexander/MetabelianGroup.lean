/-
The metabelian group of a module over the integral Laurent polynomials.
-/
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The metabelian group of an Alexander module

A module over the integral Laurent polynomials `ℤ[T;T⁻¹]` is an abelian group on which the infinite
cyclic group acts, its generator as multiplication by `T`.  The semidirect product of the two is a
metabelian group.  For the Alexander module of a knot it is the quotient of the knot group by its
second commutator subgroup; for the trefoil the module is `ℤ[T;T⁻¹] / (T² - T + 1)`.

## Main definitions

* `Published3.MetabelianGroup M`: the semidirect product of a module `M` over `ℤ[T;T⁻¹]` with the
  infinite cyclic group.
-/

open LaurentPolynomial

namespace Published3

variable (M : Type*) [AddCommGroup M] [Module ℤ[T;T⁻¹] M]

/-- The action of the infinite cyclic group on a module over the Laurent polynomials: the integer
`n` acts as multiplication by `T ^ n`. -/
noncomputable def powerAction : Multiplicative ℤ →* MulAut (Multiplicative M) :=
  (MulAutMultiplicative M).symm.toMonoidHom.comp
    ((DistribMulAction.toAddAut ℤ[T;T⁻¹]ˣ M).comp (AddMonoidAlgebra.of ℤ ℤ).toHomUnits)

/-- The **metabelian group** `M ⋊ ℤ` of a module `M` over the integral Laurent polynomials: the
semidirect product of the additive group of `M` with the infinite cyclic group, whose generator acts
on `M` as multiplication by `T`.  When `M` is the Alexander module of a knot, this is the quotient
of the knot group by its second commutator subgroup.

See more: cot-knot-concordance-whitney p.46
See more: friedl-vidussi-survey-twisted-alexander p.25
Convention: both factors are written multiplicatively; conjugation by the generator of the second factor is multiplication by `T` on the first. -/
abbrev MetabelianGroup : Type _ :=
  Multiplicative M ⋊[powerAction M] Multiplicative ℤ

end Published3
