import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.IsTensorProduct

namespace Ideal

variable {A : Type*} [Ring A] (I : Ideal A) [I.IsTwoSided]

/-- Let `I` be an ideal of a ring `A` and `e` an element of `A ⧸ I`. An element `f ∈ A` *lifts*
the idempotent `e` if `f` is idempotent and `f + I = e`. Then `e` is also idempotent, being the
image of an idempotent. A preimage of `e` that is not itself idempotent does not lift `e`.

See more: Webb, *A Course in Finite Group Representation Theory*, §7.1, p. 112, prose.
Catalogue: rt-def-lifting-idempotent. -/
def IsIdempotentLift (f : A) (e : A ⧸ I) : Prop :=
  IsIdempotentElem f ∧ Ideal.Quotient.mk I f = e

/-- *Idempotents lift from `A ⧸ I` to `A`*: for every idempotent `e` of `A ⧸ I` there is an
idempotent `f ∈ A` with `f + I = e`. Only idempotents of the quotient have to lift. This holds,
for example, when `I` is a nil ideal. It fails for `I = 6ℤ ⊆ ℤ`, since `3` is idempotent in
`ℤ ⧸ 6ℤ` but the only idempotents of `ℤ` are `0` and `1`.

See more: Webb, *A Course in Finite Group Representation Theory*, §7.1, p. 112, prose.
Catalogue: rt-def-lifting-idempotents. -/
def IdempotentsLift : Prop :=
  ∀ e : A ⧸ I, IsIdempotentElem e → ∃ f : A, I.IsIdempotentLift f e

end Ideal

namespace Module

variable {R : Type*} [CommRing R] (I : Ideal R) (A : Type*) [Ring A] [Algebra R A]
variable (U : Type*) [AddCommGroup U] [Module A U] [Module R U] [IsScalarTower R A U]
variable (V : Type*) [AddCommGroup V] [Module (R ⧸ I) V] [Module A V] [Module R V]
  [IsScalarTower R (R ⧸ I) V] [IsScalarTower R A V]

/-- Let `R` be a commutative ring, `I` an ideal of `R`, `R' = R ⧸ I`, and `A` an `R`-algebra. An
`A`-module `U` is a *lift* of the `R' ⊗_R A`-module `V` (and `V` *can be lifted to* `U`) if
`V ≅ R' ⊗_R U` as `R' ⊗_R A`-modules, i.e. `V` is the reduction of `U` modulo `I`.

An `R' ⊗_R A`-module is an `A`-module with an `R'`-action that restricts to the same
`R`-action; this is how `V` is given. The `R'`- and `A`-actions on `V` commute, because
`R → R'` is surjective and `algebraMap R A` is central. The isomorphism is recorded as an
`A`-linear map `f : U → V` whose `R'`-linearisation `R' ⊗_R U → V`, `r ⊗ u ↦ r • f u`, is
bijective. That is Mathlib's `IsBaseChange R' f`. The linearisation commutes with `A` because
`f` does and the `R'`- and `A`-actions on `V` commute, so it is an isomorphism of
`R' ⊗_R A`-modules. Conversely, such an isomorphism restricted along `u ↦ 1 ⊗ u` gives `f`.
Webb's standing case is `R` local with `I` its maximal ideal and `A = RG`. Here `R`, `I` and `A`
are arbitrary.

See more: Webb, *A Course in Finite Group Representation Theory*, §9.1, unnumbered, p. 141.
Catalogue: rt-def-lift-representation. -/
def IsLift : Prop :=
  ∃ f : U →ₗ[A] V, IsBaseChange (R ⧸ I) (f.restrictScalars R)

end Module
