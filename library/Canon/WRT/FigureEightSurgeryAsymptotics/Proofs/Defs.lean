import Canon.Hyperbolic.Lobachevsky
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LevelDilog

/-!
# The potential of the surgeries on the figure-eight knot

After the substitution `a = N + k`, `b = N - k` (up to reflections) the double sum of the
invariant is a sum over a lattice in the variables `α`, `β` of products of two quantum
dilogarithms of level `r / 2` and a Gaussian phase in `β - α`.  Its exponential rate is
`r / (4 π)` times the potential `lob α + lob β + π i (β - α) + i p (β - α)² / 4`.

## Main definitions

* `WRT.FigureEightAsymptotics.factor r α`: the interpolation of the inverse of
  `∏_{j ≤ a} 2 sin (2 π j / r)` at `α = 2 π (a + 1/2) / r`.
* `WRT.FigureEightAsymptotics.lob`: its rate, equal to `2 Λ` on the real interval `(0, π)`.
* `WRT.FigureEightAsymptotics.potential`: the potential.
* `WRT.FigureEightAsymptotics.IsSaddle`: its critical points over the square `(0, π/2)²`.
* `WRT.FigureEightAsymptotics.envelope`: the bound of the real part of the rate of a factor.
* `WRT.FigureEightAsymptotics.latticeSum`: the double sum in the new variables.
-/

noncomputable section

open Complex Canon.QuantumDilog
open scoped Real

namespace WRT.FigureEightAsymptotics

/-- The interpolation of `1 / ∏_{j ≤ a} 2 sin (2 π j / r)` at `α = 2 π (a + 1/2) / r`: the quantum
dilogarithm of level `r / 2` at `α / π` with its imaginary quadratic part removed. -/
def factor (r : ℕ) (α : ℂ) : ℂ :=
  (Real.sqrt (2 / r) : ℝ) *
    cexp (VolumeConjecture.Expansion.levelDilog ((r : ℝ) / 2) (α / π) -
      VolumeConjecture.Expansion.levelDilog ((r : ℝ) / 2) (1 / 2) +
      I * r * (α - π / 2) ^ 2 / (4 * π))

/-- The rate of `factor`: on the real interval `(0, π)` it is twice Lobachevsky's function. -/
def lob (α : ℂ) : ℂ :=
  2 * π * (dilog (α / π) - dilog (1 / 2)) + I * (α - π / 2) ^ 2

/-- The derivative of `lob`, equal to `-2 log (2 sin α)` on the real interval. -/
def lobDeriv (α : ℂ) : ℂ :=
  -2 * log (1 - cexp (2 * I * α)) + 2 * I * (α - π / 2)

/-- The potential of the surgery with slope `p`. -/
def potential (p : ℤ) (α β : ℂ) : ℂ :=
  lob α + lob β + π * I * (β - α) + I * p * (β - α) ^ 2 / 4

/-- A critical point of the potential over the square `(0, π/2)²`. -/
structure IsSaddle (p : ℤ) (α β : ℂ) : Prop where
  /-- The first coordinate lies over the open interval. -/
  re_mem_left : α.re ∈ Set.Ioo 0 (π / 2)
  /-- The second coordinate lies over the open interval. -/
  re_mem_right : β.re ∈ Set.Ioo 0 (π / 2)
  /-- The derivative in the first variable vanishes. -/
  deriv_left : lobDeriv α - π * I - I * p * (β - α) / 2 = 0
  /-- The derivative in the second variable vanishes. -/
  deriv_right : lobDeriv β + π * I + I * p * (β - α) / 2 = 0

/-- The real part of `lob (x + i s)`, extended by continuity to `x = 0`. -/
def height (x s : ℝ) : ℝ :=
  2 * Hyperbolic.lobachevsky x + ∫ u in (0 : ℝ)..s, 2 * arg (Complex.sin (x + u * I))

/-- A continuous bound of the rate of `‖factor‖` at `x + i s`, also for `x` slightly left of
`0`, where the factors `2 sin` of the difference equation enter. -/
def envelope (x s : ℝ) : ℝ :=
  height |x| s + 4 * max (-x) 0 * Real.log (2 * Real.sqrt (x ^ 2 + Real.sinh s ^ 2))

/-- The bound of the real part of the potential at `(α + i s, β + i t)`. -/
def potentialBound (p : ℤ) (α β s t : ℝ) : ℝ :=
  envelope α s + envelope β t - (π + p * (β - α) / 2) * (t - s)

/-- The product `∏_{1 ≤ j ≤ a} 2 sin (2 π j / r)`. -/
def sineProduct (r a : ℕ) : ℝ :=
  ∏ j ∈ Finset.range a, 2 * Real.sin (2 * π * (j + 1) / r)

/-- The summand in the variables `a`, `b`. -/
def latticeTerm (p : ℤ) (r a b : ℕ) : ℂ :=
  Real.sin (π * ((b : ℝ) - a) / r) * cexp (π * I * ((b : ℂ) - a) / 2) *
    cexp (π * I * p * ((b : ℂ) - a) ^ 2 / (4 * r)) /
      ((sineProduct r a * sineProduct r b : ℝ) : ℂ)

/-- The double sum in the variables `a`, `b` with `a + b ≤ r - 2`. -/
def latticeSum (p : ℤ) (r : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (r - 1), ∑ b ∈ Finset.range (r - 1 - a), latticeTerm p r a b

end WRT.FigureEightAsymptotics

end
