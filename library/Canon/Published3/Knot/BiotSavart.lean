/-
The magnetic field of a current along a curve, by the law of Biot and Savart.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The law of Biot and Savart

A current that flows along a closed curve in `ℝ³` has a magnetic field, which is an integral over
the curve. The integral of the field along a second curve is the linking integral of Gauss.

## Main definitions

* `Published3.biotSavartDensity B t x`: the integrand of the field at the point `x`, at the
  parameter `t` of the curve `B`.
* `Published3.biotSavartField μ j B x`: the field at `x` of a current of strength `j` along `B`.
-/

noncomputable section

namespace Published3

/-- The integrand of the magnetic field at the point `x` of a current along the curve `B` in `ℝ³`:
the vector `B'(t) × (x - B(t)) / |x - B(t)|³`.

It is used for differentiable curves and points with `x ≠ B(t)`. The scalar product of this vector,
taken at the point `A(s)` of a second curve, with `A'(s)` is the integrand of the linking integral
of Gauss.

See more: walker-wang-3-1-tqfts p.3
Convention: the constant in front of the integral is left out; the length of the chord stands in the denominator with its third power, as in the law of Biot and Savart, where the source prints the first power. -/
def biotSavartDensity (B : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (‖x - B t‖ ^ 3)⁻¹ • WithLp.toLp 2 (crossProduct (deriv B t).ofLp (x - B t).ofLp)

/-- The **magnetic field** at the point `x` of a current of strength `j` along the closed curve `B`
in `ℝ³`, by the law of Biot and Savart: `μ j / 4π` times the integral over `B` of
`B'(t) × (x - B(t)) / |x - B(t)|³`, where `μ` is the magnetic constant. The point `x` is not on `B`.

See more: walker-wang-3-1-tqfts p.3
Convention: the curve has period one; the length of the chord stands in the denominator with its third power, as in the law of Biot and Savart, where the source prints the first power; for a point `x` on `B` an integral that does not exist counts as `0`. -/
def biotSavartField (μ j : ℝ) (B : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (μ * j / (4 * Real.pi)) • ∫ t in (0 : ℝ)..1, biotSavartDensity B t x

end Published3

end
