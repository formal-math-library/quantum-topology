import Mathlib.Algebra.Ring.Defs

/-!
# Trivial rings

A commutative ring is trivial when zero is its only element.
-/

/-- A commutative ring `R` (with unit) is trivial when its only element is the additive
identity: every `a : R` equals `0`, so that `R = {0}`.
See more: shoup-computational-intro p.186 -/
def IsTrivialRing (R : Type*) [CommRing R] : Prop :=
  ∀ a : R, a = 0
