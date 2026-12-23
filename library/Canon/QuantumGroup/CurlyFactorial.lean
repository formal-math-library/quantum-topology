/-
The quantum factorial `{n}!` at the root of unity `e^{2πi/r}`.
-/
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Order.Interval.Finset.Nat

/-!
# The quantum factorial `{n}!` at a root of unity

In the state sums of Turaev and Viro at the level `r` the quantum integer `{i}` is the complex
number `q ^ i - q ^ (-i)` with `q = e^{2πi/r}`; no division by `q - q⁻¹` is made, in contrast
with the balanced quantum integer `[i]`.  The quantum factorial `{n}!` is the product of the
first `n` of these numbers.

## Main definition

* `QuantumGroup.curlyFactorial r n`: the complex number `{n}! = {1} {2} ⋯ {n}`.
-/

namespace QuantumGroup

/-- The quantum factorial `{n}!` at the level `r`: the product over `i = 1, …, n` of the complex
numbers `{i} = q ^ i - q ^ (-i)`, where `q = e^{2πi/r}`.  The product over no factors, `{0}!`,
is `1`.

See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-gromov-norm p.7
Convention: every natural number `r` is allowed, where the source takes `r` odd and at least `3`; for `r = 0` the number `q` is `1`, so `{n}!` is `0` for `n ≥ 1`. -/
noncomputable def curlyFactorial (r n : ℕ) : ℂ :=
  ∏ i ∈ Finset.Icc 1 n,
    (Complex.exp (2 * Real.pi * Complex.I / r) ^ i -
      (Complex.exp (2 * Real.pi * Complex.I / r) ^ i)⁻¹)

end QuantumGroup
