/-
The phase function of Racah's sum for a quantum 6j-symbol, and its saddle point.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The phase function of a quantum `6j`-symbol

Racah's formula writes a quantum `6j`-symbol at `q = exp (π i / r)` as an alternating sum over an
integer `z` of quotients of products of the numbers `sin (π k / r)`. Four lower bounds `r τ₀`, …,
`r τ₃` and four upper bounds `r κ₀`, …, `r κ₃` of `z` occur: the face sums of the labels, their
quadrilateral sums and `r - 2`. Up to a factor that does not depend on `z` and a factor of
polynomial growth, the summand is `exp (r φ (z / r))`, where `φ` is the *phase function*. The value
of `φ` at its critical point governs the asymptotics of the symbol for large `r`.

## Main definitions

* `Published.SixJ.logSine u`: the logarithm of `sin (π u)`.
* `Published.SixJ.logSineIntegral v`: the integral of `log sin (π u)` from `0` to `v`.
* `Published.SixJ.phaseFunction τ κ w`: the phase function of the bounds `τ` and `κ`.
* `Published.SixJ.IsPhaseSaddle τ κ w`: `w` is the saddle point of the phase function.
-/

noncomputable section

open Complex

open scoped Real

namespace Published.SixJ

/-- The *logarithm of the sine*: the holomorphic branch of `log sin (π u)` on the complex plane
without the real numbers `u ≤ 0` and `u ≥ 1` that is real for `0 < u < 1`. It is written with the
principal value of the logarithm by means of the identity
`2 sin (π u) = (1 - exp (2 π i u)) exp (-π i (u - 1 / 2))`, where the first factor has a positive
real part if `u` is in the upper half plane; in the lower half plane `-i` takes the place of `i`.

See more: standard notion (logarithm of the sine)
Convention: at the other real numbers, if they are not integers, the value is the limit from the upper half plane; at an integer `u`, where the sine vanishes, the logarithm of zero is taken to be zero, so the value is `-π i (u - 1 / 2) - log 2`. -/
def logSine (u : ℂ) : ℂ :=
  let i : ℂ := if 0 ≤ u.im then I else -I
  log (1 - exp (2 * π * i * u)) - π * i * (u - 1 / 2) - Real.log 2

/-- The *log-sine integral* `∫_0^v log sin (π u) du`: the antiderivative of `log sin (π v)` that
vanishes at `0`, on the complex plane without the real numbers `v ≤ 0` and `v ≥ 1`. The integral is
taken along the segment from `0` to `v`. For real numbers `v` between `0` and `1` it is the
Lobachevsky function in another normalisation.

See more: standard notion (log-sine integral)
Convention: a complex variable is allowed; `Λ (π v)`, for real `v` between 0 and 1, is `-π` times the value, minus `π v log 2`. -/
def logSineIntegral (v : ℂ) : ℂ :=
  v * ∫ t in (0 : ℝ)..1, logSine (t * v)

/-- The *phase function* of a quantum `6j`-symbol: the function
`φ w = π i w - ∑ₐ S (w - τₐ) - ∑ₐ S (κₐ - w)`, where `S` is the log-sine integral, and `τ` and `κ`
are the four lower and the four upper bounds in Racah's sum, divided by `r`.

See more: standard notion (exponent of the summand in Racah's sum at a root of unity)
Convention: the first term comes from the signs of the sum, written as `exp (π i z)`. -/
def phaseFunction (τ κ : Fin 4 → ℝ) (w : ℂ) : ℂ :=
  π * I * w - ∑ a, logSineIntegral (w - τ a) - ∑ a, logSineIntegral (κ a - w)

/-- The complex number `w` is the *saddle point* of the phase function: the critical point in the
upper half plane whose real part lies between the least lower bound and the greatest upper bound.

See more: standard notion (saddle point of Racah's sum at a root of unity)
Convention: the saddle point is the one in the upper half plane, where the signs are `exp (π i z)`. -/
def IsPhaseSaddle (τ κ : Fin 4 → ℝ) (w : ℂ) : Prop :=
  (∃ a b, w.re ∈ Set.Ioo (τ a) (κ b)) ∧ 0 < w.im ∧ deriv (phaseFunction τ κ) w = 0

end Published.SixJ
