/-
The reversal of positive words in an Artin monoid.
-/
import Canon.Lemmas.Links3.Coxeter.ArtinReversal

/-!
# Reversal in Artin monoids

The braid relations `s t s ⋯ = t s t ⋯` keep their form when all words are read backwards.  So the
Artin monoid has an anti-automorphism that fixes the generators.

## Main definitions

* `Published3.Coxeter.ArtinMonoid.reverse x`: the element `x` read backwards.
-/

namespace Published3.Coxeter.ArtinMonoid

open MulOpposite

variable {B : Type*} {M : CoxeterMatrix B}

/-- The homomorphism to the opposite monoid that fixes the generators. -/
def reversalHom (M : CoxeterMatrix B) : ArtinMonoid M →* (ArtinMonoid M)ᵐᵒᵖ :=
  PresentedMonoid.lift (fun s => op (generator M s)) fun _ _ h =>
    lift_op_eq (braidRelationsHold M) h

/-- The **reversal** of an Artin monoid, the anti-automorphism that fixes the generators: it sends
the product `σ_{s₁} ⋯ σ_{s_l}` to `σ_{s_l} ⋯ σ_{s₁}`.

See more: standard textbooks -/
def reverse (x : ArtinMonoid M) : ArtinMonoid M :=
  (reversalHom M x).unop

end Published3.Coxeter.ArtinMonoid
