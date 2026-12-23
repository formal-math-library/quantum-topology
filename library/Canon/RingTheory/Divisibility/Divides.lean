import Mathlib.Algebra.Ring.Defs

/-!
# Divisibility in a commutative ring

The relation "`a` divides `b`" on a commutative ring, in the form `a * r = b` for some `r`.

## Main definitions

* `Ring.Divides a b`: some `r` in the ring has `a * r = b`.

It agrees with Mathlib's `a ∣ b`; the tests prove this.
-/

namespace Ring

/-- The element `a` divides the element `b` of the commutative ring `R`: there is an `r` in `R`
with `a * r = b`. Zero divides zero, and nothing else.

See more: shoup-computational-intro p.188 -/
def Divides {R : Type*} [CommRing R] (a b : R) : Prop :=
  ∃ r : R, a * r = b

end Ring
