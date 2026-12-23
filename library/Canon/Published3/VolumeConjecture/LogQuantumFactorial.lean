/-
The logarithm of a quantum factorial at a root of unity.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The logarithm of a quantum factorial

At a root of unity the quantum integers `{j} = e^{ijt} - e^{-ijt}` have the absolute values
`|2 sin (j t)|`. The sum of the logarithms of these numbers is a Riemann sum of the integral that
defines the Lobachevsky function, and so the growth of quantum factorials is that of volumes of
hyperbolic tetrahedra.

## Main definition

* `Published3.logQuantumFactorial t k`: the logarithm of the absolute value of `{k}!`.
-/

namespace Published3

/-- The **logarithm of a quantum factorial**: the logarithm of the absolute value of
`{k}! = {1} {2} ⋯ {k}`, where `{j} = e^{ijt} - e^{-ijt}`, written as the sum of the numbers
`log |2 sin (j t)|` over `j = 1, …, k`.

See more: garoufalidis-le-asymptotics-colored-jones p.18
Convention: the angle `t` is arbitrary, in the source it is `π / n`; a factor that vanishes is left out, the source has none. -/
noncomputable def logQuantumFactorial (t : ℝ) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 k, Real.log |2 * Real.sin (j * t)|

end Published3
