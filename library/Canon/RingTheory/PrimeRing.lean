/-
Prime rings (noncommutative).
-/
import Mathlib.Algebra.Ring.Defs
import Mathlib.Logic.Nontrivial.Defs

/-!
# Prime rings

A (possibly noncommutative) ring `R` is *prime* when it is nonzero and, for all `a b : R`,
`a R b = 0` forces `a = 0` or `b = 0`.  For commutative rings this is the notion of an integral
domain; matrix rings over domains are the basic noncommutative examples.
-/

/-- A ring `R` is a prime ring if it is nontrivial and, whenever `a * r * b = 0` for every
`r : R`, then `a = 0` or `b = 0`.

See more: fkl-unicity p.4
Convention: the zero ring is excluded, as in the standard definition (Lam, McConnell-Robson); the source needs this: the centre of a prime ring is an integral domain (p.5) whose field of fractions it takes (p.2), and the zero ring has none -/
def IsPrimeRingB (R : Type*) [Ring R] : Prop :=
  Nontrivial R ∧ ∀ a b : R, (∀ r : R, a * r * b = 0) → a = 0 ∨ b = 0
