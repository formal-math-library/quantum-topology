import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Quantum integers at a complex number

For a complex number `q` and an integer `n` the quantum integer is
`[n] = (q ^ n - q ^ (-n)) / (q - q⁻¹)`, and the quantum factorial of a natural number `n` is
`[n]! = [n] [n - 1] ⋯ [1]`. These are the numbers from which the quantum `6j`-symbols at a root
of unity are built: there `q` is a root of unity and `q ^ 2` has order `r ≥ 3`, the quantum
integers are real, `[n]` vanishes exactly for `n` divisible by `r`, and `[n]!` vanishes exactly
for `n ≥ r`.

## Main definitions

* `Complex.quantumInt q n`: the quantum integer `[n]`.
* `Complex.quantumFactorial q n`: the quantum factorial `[n]!`.
-/

namespace Complex

/-- The quantum integer `[n] = (q ^ n - q ^ (-n)) / (q - q⁻¹)` of an integer `n` at a complex
number `q`.

See more: chen-yang-volume-conjectures-rt-tv p.4
Convention: the source takes `q` a root of unity with `q ^ 2` of order at least 3, so that `q - q⁻¹ ≠ 0`; at `q = 0`, `1` and `-1`, outside that domain, the quotient is a division by zero and the value is `0`. -/
noncomputable def quantumInt (q : ℂ) (n : ℤ) : ℂ :=
  (q ^ n - q ^ (-n)) / (q - q⁻¹)

/-- The quantum factorial `[n]! = [n] [n - 1] ⋯ [1]` of a natural number `n` at a complex number
`q`; the empty product gives `[0]! = 1`.

See more: chen-yang-volume-conjectures-rt-tv p.4 -/
noncomputable def quantumFactorial (q : ℂ) (n : ℕ) : ℂ :=
  ∏ k ∈ Finset.range n, quantumInt q (k + 1)

end Complex
