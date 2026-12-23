import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.Star.Module
import Mathlib.Data.Complex.Basic

/-!
# Trace-preserving conditional expectations

In a star-algebra `B` with a linear functional `tr` that is a faithful trace on a star-subalgebra
`R`, the conditional expectation of `R` onto a smaller star-subalgebra `S` that preserves `tr`
sends `x` in `R` to the element `E x` of `S` with `tr (z * E x) = tr (z * x)` for all `z` in `S`.
There is at most one such element, and the map `E` is a projection of `R` onto `S` that is a map
of `S`-`S` bimodules and preserves `tr`. This is the form in which the conditional expectations
between the levels of a Jones tower and between its relative commutants are used.

## Main definitions

* `Subfactor.IsTraceExpectation tr S R E`: the map `E` restricts to the conditional expectation
  of `R` onto `S` that preserves `tr`.
-/

namespace Subfactor

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- The map `E` restricts to the conditional expectation of the star-subalgebra `R` onto its
star-subalgebra `S` that preserves the faithful trace `tr` of `R`: `S` is contained in `R`; for
every `x` in `R` the value `E x` lies in `S` and satisfies `tr (z * E x) = tr (z * x)` for all `z`
in `S`; and the functional `tr` is a faithful trace on `R`, that is, `tr (a * b) = tr (b * a)` for
`a`, `b` in `R`, and `tr (star y * y)` is a positive real number for every nonzero `y` in `R`.
Faithfulness makes the relation determine `E x`. Values of `E` outside `R` play no role.

See more: jones-planar-algebras-i p.116
Convention: the expectation is a function on the ambient algebra of which only the values on `R` are constrained, the source's case being `R` the whole algebra; the trace is asked to be tracial, positive and faithful on `R`, and its value at `1` is not fixed. -/
structure IsTraceExpectation (tr : B →ₗ[ℂ] ℂ) (S R : StarSubalgebra ℂ B) (E : B → B) : Prop where
  /-- The smaller algebra lies in the larger one. -/
  le : S ≤ R
  /-- The values on `R` lie in `S` and satisfy the defining relation. -/
  apply_mem : ∀ x ∈ R, E x ∈ S ∧ ∀ z ∈ S, tr (z * E x) = tr (z * x)
  /-- The functional is tracial on `R`. -/
  tr_mul_comm : ∀ a ∈ R, ∀ b ∈ R, tr (a * b) = tr (b * a)
  /-- The functional is positive and faithful on `R`. -/
  tr_star_mul_self_pos : ∀ y ∈ R, y ≠ 0 → ∃ r : ℝ, 0 < r ∧ tr (star y * y) = r

end Subfactor
