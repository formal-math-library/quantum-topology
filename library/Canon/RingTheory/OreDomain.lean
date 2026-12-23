/-
Ore domains: domains in which nonzero elements have nonzero common right multiples.
-/
import Mathlib.Algebra.Ring.Opposite

/-!
# Ore domains

`IsOreDomain R` says that the ring `R` is a domain in which any two nonzero elements have a
nonzero common right multiple: the right ideals `aR` and `bR` meet outside zero. A ring has a
skew field of right fractions `a b⁻¹` exactly when it is such a domain
(`Canon.Lemmas.RingTheory.OreDomain`).

The condition on common multiples is `RightOreCondition`. The left-handed notion, with common
left multiples, is the same notion for the opposite ring, `IsOreDomain Rᵐᵒᵖ`; a ring with both
is a two-sided Ore domain.
-/

/-- The right Ore condition on a ring `R`: any two nonzero elements `a`, `b` have a nonzero
common right multiple `a * c = b * d`. -/
def RightOreCondition (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, a ≠ 0 → b ≠ 0 → ∃ c d : R, a * c = b * d ∧ a * c ≠ 0

/-- A ring `R` is an *Ore domain* when it is a domain, a nonzero ring without zero divisors, in
which any two nonzero elements `a`, `b` have a nonzero common right multiple `a * c = b * d`:
the right ideals `aR` and `bR` meet outside zero.

See more: berenstein-zelevinsky-quantum-cluster p.39
Convention: the side is that of the source's formula `aR ∩ bR ≠ 0`, which it calls the (left) Ore condition and most authors the right one: common right multiples, giving right fractions `a b⁻¹`. Common left multiples are `IsOreDomain Rᵐᵒᵖ`; two-sided Ore domains, as in Goodearl and Warfield, have both. -/
def IsOreDomain (R : Type*) [Ring R] : Prop :=
  IsDomain R ∧ RightOreCondition R
