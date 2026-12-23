/-
The sign of the double points of a closed curve.
-/
import Mathlib.Algebra.Group.Int.Units
import Mathlib.Data.Set.Card
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The sign of the double points

For `SLₙ` at `q = 1` every self-crossing of a closed curve contributes the sign `(-1)^(n-1)`.

## Main definitions

* `Surface.doublePointSign n α`: `(-1)^(n-1)` to the number of double points of `α`.
-/

open Set

noncomputable section

namespace Surface

variable {M : Type*} [TopologicalSpace M]

/-- The double points of a closed curve: the points through which it passes at two different
times. -/
def doublePoints (α : C(AddCircle (1 : ℝ), M)) : Set M :=
  {p | ∃ a b, a ≠ b ∧ α a = p ∧ α b = p}

/-- **The sign of the double points** of the closed curve `α` for `SLₙ`: `(-1)^(n-1)` raised to
the number of points through which `α` passes at two different times.  It is meant for
generically immersed curves, which have finitely many such points.

See more: standard textbooks
Convention: n is at least 1; for n = 0 the exponent n - 1 is read as 0, and infinitely many double points are counted as 0, so that the sign is 1 in both cases. -/
def doublePointSign (n : ℕ) (α : C(AddCircle (1 : ℝ), M)) : ℤˣ :=
  (-1) ^ ((n - 1) * (doublePoints α).ncard)

end Surface
