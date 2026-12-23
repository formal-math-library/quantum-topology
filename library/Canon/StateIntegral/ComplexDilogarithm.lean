import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Faddeev's quantum dilogarithm for a complex parameter

Andersen and Kashaev define Faddeev's quantum dilogarithm as a function of two complex arguments.
Their integral converges for every parameter `b` that is not imaginary, and is unchanged by
`b ↦ -b`.  For their TQFT `ℏ = (b + b⁻¹) ^ (-2)` is positive, so `b` is real or lies on the unit
circle.

## Main definitions

* `Complex.faddeevPhiC b z`: Faddeev's quantum dilogarithm for `re b ≠ 0`, continued to the plane.
-/

noncomputable section

namespace Complex

/-- The logarithm of the quantum dilogarithm in its strip: the integral of
`exp (-2izw) / (4 w sinh (bw) sinh (w/b))` along the line `Im w = (1 / re b + 1 / re b⁻¹)⁻¹`,
which lies above the origin and below the other poles of the integrand. -/
def faddeevPhiLog (b z : ℂ) : ℂ :=
  let c : ℝ := (b.re⁻¹ + b⁻¹.re⁻¹)⁻¹
  ∫ t : ℝ, exp (-2 * I * z * (t + c * I)) /
    (4 * sinh (b * (t + c * I)) * sinh ((t + c * I) / b) * (t + c * I))

/-- The period `β` with which the quantum dilogarithm is continued: the one of `b`, `b⁻¹` with
the smaller real part, `b` in case of a tie. -/
def faddeevPeriod (b : ℂ) : ℂ :=
  if b.re ≤ b⁻¹.re then b else b⁻¹

/-- Faddeev's **quantum dilogarithm** `Φ_b` for a complex parameter `b` with non-zero real part,
the same for `b` and `-b`, so below `b` stands for the one with positive real part; as a function
of `z` it is the exponential of the integral of
`exp (-2izw) / (4 w sinh (bw) sinh (w/b))` along the real axis deformed to pass above the origin
wherever `|Im z| < re β`, `β` being one of `b`, `b⁻¹` with the smaller real part, and is continued
from there by the functional equation `Φ_b(z - iβ/2) = (1 + exp (2πβz)) Φ_b(z + iβ/2)`, applied
as many times as are needed. The band `|Im z| < re β` is the whole strip
`|Im z| < re (b + b⁻¹) / 2` for `b` on the unit circle; for real `b` the function is also the
exponential of the integral on the whole strip, where it is `Complex.faddeevPhi`. The parameters with
positive `ℏ = (b + b⁻¹) ^ (-2)` are these two kinds.

See more: andersen-kashaev-tqft-quantum-teichmuller p.10
Convention: for imaginary b, 0 included, the source's integral diverges at both ends of the line and the default is 1; at a pole of the continuation the value is 0. -/
def faddeevPhiC (b z : ℂ) : ℂ :=
  let a : ℂ := if b.re < 0 then -b else b
  let β : ℂ := faddeevPeriod a
  let n : ℕ := ⌊|z.im| / β.re⌋₊
  if a.re ≤ 0 then 1
  else if 0 ≤ z.im then exp (faddeevPhiLog a (z - n * β * I)) /
    ∏ j ∈ Finset.range n, (1 + exp (2 * Real.pi * β * (z - (j + 1 / 2) * β * I)))
  else exp (faddeevPhiLog a (z + n * β * I)) *
    ∏ j ∈ Finset.range n, (1 + exp (2 * Real.pi * β * (z + (j + 1 / 2) * β * I)))

end Complex
