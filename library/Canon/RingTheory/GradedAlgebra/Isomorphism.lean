import Mathlib.RingTheory.GradedAlgebra.RingHom

/-!
# Isomorphisms of graded rings

A homomorphism of graded rings is an isomorphism when it has an inverse that respects the degrees
as well.  Between two gradings this is the same as bijectivity.  For arbitrary families of parts,
to which Mathlib's homomorphisms of graded rings apply, bijectivity is weaker, since the image of
a part may be smaller than the part of the same degree.

## Main definitions

* `GradedRingHom.IsIsomorphism f`: the homomorphism `f` is an isomorphism of graded rings.
-/

variable {ι A B σ τ : Type*} [Semiring A] [Semiring B] [SetLike σ A] [SetLike τ B]
  {𝒜 : ι → σ} {ℬ : ι → τ}

/-- A homomorphism `f` of graded rings is an **isomorphism of graded rings** when a homomorphism of
graded rings in the other direction is inverse to it on both sides.  Equivalently it is bijective
and maps the part of each degree onto the part of that degree.  When the parts make both rings
graded rings, it is equivalent to bijectivity.

See more: standard textbooks
Convention: as for Mathlib's graded ring homomorphisms, the two families of parts need not be gradings; where both are gradings, this is the usual isomorphism of graded rings. -/
def GradedRingHom.IsIsomorphism (f : GradedRingHom 𝒜 ℬ) : Prop :=
  ∃ g : GradedRingHom ℬ 𝒜, (∀ a, g (f a) = a) ∧ ∀ b, f (g b) = b
