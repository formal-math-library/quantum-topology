import Canon.LinearAlgebra.TensorProduct.Elementary
import Canon.RingTheory.Ideal.Arithmetic
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.DedekindDomain.SInteger

open scoped nonZeroDivisors

/-- A multiplicative subset of a commutative ring `A`: a subset `S` with `0 ∉ S`, `1 ∈ S`, and
`a b ∈ S` whenever `a ∈ S` and `b ∈ S`. It is recorded as a `Submonoid A` (the unit and closure
laws) together with the law `0 ∉ S`.

Original citation: Milne, Algebraic Number Theory, Ch. 1.
See more: Stevenhagen, Number Rings, §2, Localization (before 2.8).
Catalogue: nt-def-multiplicative-subset. -/
structure MultiplicativeSubset (A : Type*) [CommRing A] extends Submonoid A where
  /-- A multiplicative subset does not contain `0`. -/
  zero_notMem' : (0 : A) ∉ carrier

namespace MultiplicativeSubset

variable {A : Type*} [CommRing A]

/-- A multiplicative subset `S` of `A` is read as the set of its elements, so that `a ∈ S` means
that `a` lies in the underlying subset.

Original citation: Milne, Algebraic Number Theory, Ch. 1.
See more: Stevenhagen, Number Rings, §2, Localization (before 2.8).
Catalogue: nt-def-multiplicative-subset. -/
instance instSetLike : SetLike (MultiplicativeSubset A) A where
  coe S := S.carrier
  coe_injective S T h := by
    cases S
    cases T
    congr
    exact SetLike.coe_injective h

/-- Membership in the underlying submonoid of a multiplicative subset is membership in the
multiplicative subset.

Original citation: Milne, Algebraic Number Theory, Ch. 1.
See more: Stevenhagen, Number Rings, §2, Localization (before 2.8).
Catalogue: nt-def-multiplicative-subset. -/
@[simp]
theorem mem_toSubmonoid (S : MultiplicativeSubset A) (a : A) : a ∈ S.toSubmonoid ↔ a ∈ S :=
  Iff.rfl

variable [IsDomain A]

/-- The ring of fractions `S⁻¹A` of a multiplicative subset `S` of an integral domain `A` with
field of fractions `K`: the subring `{a/b ∈ K | a ∈ A, b ∈ S}` of `K`, recorded as an
`A`-subalgebra of `K`. It is Mathlib's `Localization.subalgebra.ofField` for the submonoid
underlying `S`, whose hypothesis `S ≤ A⁰` is the law `0 ∉ S` in a domain.

Original citation: Milne, Algebraic Number Theory, Ch. 1.
See more: Stevenhagen, Number Rings, §2, Localization (before 2.8).
Catalogue: nt-con-localization-of-a-ring. -/
noncomputable def ringOfFractions (S : MultiplicativeSubset A) (K : Type*) [Field K] [Algebra A K]
    [IsFractionRing A K] : Subalgebra A K :=
  Localization.subalgebra.ofField K S.toSubmonoid
    (le_nonZeroDivisors_of_noZeroDivisors S.zero_notMem')

end MultiplicativeSubset
