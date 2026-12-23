/-
The future cone of Minkowski space.
-/
import Canon.Geometry.Hyperbolic.Hyperboloid

/-!
# The future cone of Minkowski space

## Main definition

* `Published3.Hyperbolic.futureCone`: the positive time-like vectors of `ℝⁿ⁺¹`.
-/

open Hyperboloid

namespace Published3.Hyperbolic

/-- The **future cone** of Minkowski space `ℝⁿ⁺¹` with the form `-X₀² + X₁² + ⋯ + Xₙ²`: the
vectors `X` on which the form is negative and whose time coordinate `X₀` is positive. They are also
called the positive time-like vectors.

Original citation: Ratcliffe, Foundations of Hyperbolic Manifolds.
See more: Fillastre, Fuchsian convex bodies: basics of Brunn–Minkowski theory, arXiv:1112.5353, Section
2.1; Allcock, An alternative to Vinberg's algorithm, arXiv:2110.03784 -/
def futureCone (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {X | lorentzForm n X < 0 ∧ 0 < X 0}

end Published3.Hyperbolic
