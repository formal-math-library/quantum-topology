/-
The quantum factorial as a product of sines.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Nat

/-!
# The quantum factorial as a product of sines

At the root of unity `q = e^{2πi/r}` the numbers `q ^ j - q ^ (-j)` are purely imaginary.  In
estimates of quantum invariants one replaces them by the real numbers `{j} = 2 sin (2πj / r)`, and
the quantum factorial by the product `{n}! = {1} {2} ⋯ {n}`.

## Main definition

* `Published3.sineFactorial r n`: the real number `{n}!` at the level `r`.
-/

namespace Published3

/-- The **quantum factorial** `{n}! = {1} {2} ⋯ {n}` at the level `r` as a product of sines: the
factors are the real numbers `{j} = 2 sin (2πj / r)`, and `{0}!` is `1`.

See more: detcherry-kalfagianni-yang-tv-volume p.16
Convention: the source has `r = 2m + 1` odd; the same product is taken for every natural number `r`, and for `r = 0` its factors are `0`. -/
noncomputable def sineFactorial (r n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 n, 2 * Real.sin (2 * Real.pi * j / r)

end Published3
