/-
The logarithm of Faddeev's quantum dilogarithm.
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The logarithm of Faddeev's quantum dilogarithm

In the strip `|Im z| < (b + b⁻¹) / 2` Faddeev's quantum dilogarithm `Φ_b(z)` is defined as the
exponential of a line integral. The integral itself is the logarithm of `Φ_b` that tends to zero as
`Re z → -∞`. At a rational point, where `b = √(M / N)` for positive integers `M` and `N`, it is
evaluated in closed form at the arguments `z = x / (2π√(M N))`.

## Main definitions

* `Published.StateIntegral.faddeevLog b z`: the logarithm of `Φ_b(z)`.
-/

noncomputable section

open Complex

namespace Published.StateIntegral

/-- The **logarithm of Faddeev's quantum dilogarithm** `Φ_b(z)`, for `b > 0` and
`|Im z| < (b + b⁻¹) / 2`: the integral of `exp (-2izw) / (4 w sinh (bw) sinh (w/b))` over the
horizontal line `Im w = min (b, b⁻¹)`, which passes above the pole at the origin and below the other
poles in the upper half-plane.

See more: garoufalidis-kashaev-evaluation-state-integrals p.14
See more: garoufalidis-kashaev-evaluation-state-integrals p.12
Convention: the height of the line, the source's `ε`, is `min (b, b⁻¹)`, and every height between the poles gives the same value; outside the strip, where the integral diverges, the value is a default. -/
def faddeevLog (b : ℝ) (z : ℂ) : ℂ :=
  let w : ℝ → ℂ := fun t => t + min b b⁻¹ * I
  ∫ t : ℝ, exp (-2 * I * z * w t) / (4 * sinh (b * w t) * sinh (w t / b) * w t)

end Published.StateIntegral
