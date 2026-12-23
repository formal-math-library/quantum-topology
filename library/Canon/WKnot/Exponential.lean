import Canon.WKnot.Expansion
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The exponential in the graded completion of the space of arrow diagrams

Bar-Natan and Dancso use one algebraic tool throughout *Finite type invariants of w-knotted
objects I*: the formal exponential `exp a = ∑ aⁿ / n!`, computed in a graded completion. The
exponentials of formula (22) are computed in the graded completion of `𝒜ˢʷ(↑)`. This file
defines that exponential, degree by degree.

## Main definitions

* `WKnot.ArrowSpace.Completion.exp`: the exponential of an element of the graded completion
  of the space of arrow diagrams.
-/

namespace WKnot

namespace ArrowSpace

namespace Completion

/-- The **exponential** of the graded completion of `𝒜ˢʷ(↑)`: the formal series
`exp a = ∑ aⁿ / n!`, summed over all `n ≥ 0`. It is given degree by degree: the term of
degree `m` of `exp a` is the sum, over `n = 0, …, m`, of the term of degree `m` of `aⁿ / n!`.
When `a` has no term of degree zero, the powers `aⁿ` with `n > m` have no term of degree `m`,
so these finite sums are the terms of the sum of the whole series.

See more: bar-natan-dancso-w-knotted-i p.37
See more: bar-natan-dancso-w-knotted-i p.6
See more: bar-natan-dancso-w-knotted-i p.16
Convention: the exponential is meant for an element without term of degree zero, where the finite sums are the sum of the whole series; for any other element the same finite sums are taken, a value without meaning. -/
noncomputable def exp (a : Completion) : Completion :=
  fun m => ∑ n ∈ Finset.range (m + 1), ((n.factorial : ℚ)⁻¹ • a ^ n) m

end Completion

end ArrowSpace

end WKnot
