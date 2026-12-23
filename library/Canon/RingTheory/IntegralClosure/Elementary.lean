import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace Ring

variable (A : Type*) [CommRing A]

/-- The normalization of a commutative ring `A`: the integral closure of `A` in its total ring of
fractions `FractionRing A`, as an `A`-subalgebra. When `A` is a domain, `FractionRing A` is the
fraction field of `A` and this is the integral closure of `A` in its fraction field; `A` is
integrally closed (normal) exactly when `normalization A = ⊥`, i.e. when the predicate
`IsIntegrallyClosed A` holds.

See more: Sutherland, *18.785 Number theory I*, Lecture 1, Definition 1.19.
Catalogue: nt-def-integral-closure-2. -/
noncomputable def normalization : Subalgebra A (FractionRing A) :=
  integralClosure A (FractionRing A)

/-- An element of `FractionRing A` lies in the normalization of `A` exactly when it is integral
over `A`.

See more: Sutherland, *18.785 Number theory I*, Lecture 1, Definition 1.19.
Catalogue: nt-def-integral-closure-2. -/
@[simp] lemma mem_normalization {x : FractionRing A} :
    x ∈ normalization A ↔ IsIntegral A x :=
  Iff.rfl

end Ring
