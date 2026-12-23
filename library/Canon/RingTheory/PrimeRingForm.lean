/-
Prime rings, in the elementwise form with the condition `1 ≠ 0`.
-/
import Mathlib.Algebra.Ring.Defs

/-!
# Prime rings: the elementwise form

A ring `R` with `1 ≠ 0` is prime when `a R b = 0` forces `a = 0` or `b = 0`.  This is the form in
which Frohman, Kania-Bartoszynska and Lê use prime rings; it agrees with `IsPrimeRingB`, which
asks for a nontrivial ring in place of `1 ≠ 0` (see the tests).

## Main definition

* `Ring.IsPrimeRing R`: the ring `R` is prime.
-/

/-- A ring `R` is a prime ring when `1 ≠ 0` in `R` and, for all elements `a` and `b` of `R`, if
`a * r * b = 0` for every `r` in `R`, then `a = 0` or `b = 0`.

See more: fkl-unicity p.4
See more: fkl-unicity p.4
Convention: the zero ring is excluded, as in the standard definition; the source does not say so, and needs it where it takes the field of fractions of the centre of a prime ring. -/
def Ring.IsPrimeRing (R : Type*) [Ring R] : Prop :=
  (1 : R) ≠ 0 ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0
