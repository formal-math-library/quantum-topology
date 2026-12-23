import Mathlib.LinearAlgebra.Lagrange
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The closed Newton–Cotes formulas

The closed Newton–Cotes formula of order `n ≥ 1` replaces the integral of a function over the unit
interval by the integral of the polynomial of degree at most `n` that agrees with the function at
the `n + 1` equally spaced points `0, 1 / n, …, 1`.  It is a weighted sum of the values at these
points.  The formulas of order one, two and four are the trapezoidal rule, Simpson's rule and
Boole's rule.

## Main definitions

* `Published2.NewtonCotes.node n k`: the point `k / n` of the unit interval.
* `Published2.NewtonCotes.weight n k`: the weight with which the value at this point counts.
-/

namespace Published2.NewtonCotes

/-- The *nodes* of the closed Newton–Cotes formula of order `n` on the unit interval: the `n + 1`
equally spaced points `k / n`, where `k = 0, …, n`.  For `n = 4` they are the five nodes of Boole's
rule.

See more: standard textbooks
Convention: the interval is `[0, 1]`, the nodes of another one being the affine images; the order is at least one in the literature, and for `n = 0` the single node is `0`. -/
noncomputable def node (n : ℕ) (k : Fin (n + 1)) : ℝ := k / n

/-- The *weights* of the closed Newton–Cotes formula of order `n` on the unit interval: the `k`-th
one is the integral from `0` to `1` of the Lagrange basis polynomial of the `k`-th node, the
polynomial of degree `n` with the value one at this node and the value zero at the others.  The
formula approximates the integral of `f` by the sum of `weight n k * f (node n k)`.  For `n = 4`
they are the weights of Boole's rule.

See more: standard textbooks
Convention: the interval is `[0, 1]`, so that the weights have the sum one; for an interval of length `h` they are multiplied by `h`. -/
noncomputable def weight (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  ∫ x in (0 : ℝ)..1, (Lagrange.basis Finset.univ (node n) k).eval x

end Published2.NewtonCotes
