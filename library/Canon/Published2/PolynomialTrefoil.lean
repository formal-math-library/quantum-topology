import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A polynomial parametrisation of the trefoil

## Main definitions

* `Published2.polynomialTrefoil`: a proper polynomial embedding of the line into three-space whose
  one-point compactification is a trefoil.
-/

namespace Published2

/-- The **polynomial trefoil**: the curve `t ↦ (t³ - 3t, t⁴ - 4t², t⁵ - 10t)` in three-space, a long
trefoil.

See more: Shastri, Polynomial representations of knots, Tohoku Math. J. 44 (1992) -/
noncomputable def polynomialTrefoil (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[t ^ 3 - 3 * t, t ^ 4 - 4 * t ^ 2, t ^ 5 - 10 * t]

end Published2
