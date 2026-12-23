/-
The fibre algebra of an algebra over a commutative ring at a point of its spectrum.
-/
import Mathlib.RingTheory.TwoSidedIdeal.Operations
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Algebra.Algebra.Hom

/-!
# The fibre algebra at a point

Let `Z` be a commutative algebra over `k` and `U` an algebra over `Z`.  A point of `Spec Z` with
values in `k` is a character `χ : Z →ₐ[k] k`; the fibre of `U` over it is `U / m_χ U`, where
`m_χ` is the kernel of `χ`.

## Main definitions

* `Algebra.FibreAlgebra U χ`: the fibre algebra `U / m_χ U`.
* `Algebra.FibreAlgebra.mk U χ`: the class of an element.
-/

namespace Algebra

variable {k Z : Type*} [CommRing k] [CommRing Z] [Algebra k Z] (U : Type*) [Ring U] [Algebra Z U]

/-- The **fibre algebra** `U_χ = U / m_χ U` of a `Z`-algebra `U` at a point `χ : Z → k`.

See more: De Concini–Kac–Procesi, Quantum coadjoint action, J. Amer. Math. Soc. 5 (1992), §5
Convention: stated for any commutative ground ring and any algebra over `Z`; the source takes a complex algebra finite over a central subalgebra `Z`. -/
def FibreAlgebra (χ : Z →ₐ[k] k) : Type _ :=
  (TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0})).ringCon.Quotient

/-- The ring structure of the quotient. -/
instance FibreAlgebra.instRing (χ : Z →ₐ[k] k) : Ring (FibreAlgebra U χ) :=
  RingCon.instRingQuotient _

/-- The action of the ground ring on the fibre algebra, through that on `U`. -/
instance FibreAlgebra.instAlgebra [Algebra k U] (χ : Z →ₐ[k] k) : Algebra k (FibreAlgebra U χ) :=
  RingCon.instAlgebraQuotient _

/-- The class in the fibre algebra of an element of `U`: the reduction `U → U_χ`.

See more: De Concini–Kac–Procesi, Quantum coadjoint action, J. Amer. Math. Soc. 5 (1992), §5 -/
def FibreAlgebra.mk (χ : Z →ₐ[k] k) : U →+* FibreAlgebra U χ :=
  (TwoSidedIdeal.span (algebraMap Z U '' {z | χ z = 0})).ringCon.mk'

end Algebra
