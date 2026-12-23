/-
The quantum triangle coefficient of three half-integer colours.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Rat.Floor

/-!
# The quantum triangle coefficient

For a nonzero complex number `v`, the square root `q^{1/2}` of the quantum parameter, the quantum
integers are `[m] = (v^m - v^{-m}) / (v - v⁻¹)` and the quantum factorials are
`[n]! = [1][2]⋯[n]`. The quantum triangle coefficient of an admissible triple of half-integer
colours is the square root of a quotient of four quantum factorials; it normalises the quantum
`6j`-symbols.

## Main definition

* `QuantumGroup.triangleCoefficient v b₀ b₁ b₂`: the quantum triangle coefficient
  `Δ(b₀, b₁, b₂)` at `v = q^{1/2}`.
-/

noncomputable section

namespace QuantumGroup

open Finset

/-- The quantum triangle coefficient of the colours `b₀`, `b₁`, `b₂` at the nonzero complex
number `v`, which stands for the square root `q^{1/2}` of the quantum parameter:
`Δ(b₀, b₁, b₂) = √([b₀ + b₁ - b₂]! [b₀ + b₂ - b₁]! [b₁ + b₂ - b₀]! / [b₀ + b₁ + b₂ + 1]!)`.

Here `[n]! = [1][2]⋯[n]` is the quantum factorial, with `[0]! = 1`, and the quantum integer is
`[m] = {m}/{1} = (v^m - v^{-m}) / (v - v⁻¹)`, where `{m} = -√-1 (v^m - v^{-m})`. The quantum
integer is written as the sum `v^{m-1} + v^{m-3} + ⋯ + v^{1-m}`, which is the quotient when
`v ≠ ±1` and is its limit `(±1)^{m-1} m` at `v = ±1`, where the quotient has no value.

The square root is the principal one, so that a negative real number `x` has the root
`√-1 √|x|`.

The coefficient is meant for the admissible triples: the triples of non-negative half-integers
with `b₂ ≤ b₀ + b₁`, `b₁ ≤ b₀ + b₂`, `b₀ ≤ b₁ + b₂` and `b₀ + b₁ + b₂` an integer, for which the
four arguments of the factorials are natural numbers. The colours are rational numbers, and the
source defines nothing for the other triples, nor where `[b₀ + b₁ + b₂ + 1]! = 0`.

Convention: `v` is a chosen square root of `q`; the root is the principal one, also of a non-real number; off the admissible triples each argument of a factorial becomes its integer part, `0` if negative; the value is `0` if the denominator vanishes; at `v = ±1` the quantum integer of `m` is `(±1)^{m-1} m`.

See more: costantino-6j-hyperbolic-volume p.7
See more: chen-yang-volume-conjectures-rt-tv p.4
See more: costantino-6j-hyperbolic-volume p.7
See more: chen-yang-volume-conjectures-rt-tv p.4 -/
def triangleCoefficient (v : ℂˣ) (b₀ b₁ b₂ : ℚ) : ℂ :=
  let quantumFactorial : ℕ → ℂ := fun n =>
    ∏ i ∈ range n, ∑ k ∈ range (i + 1), (v : ℂ) ^ ((i : ℤ) - 2 * (k : ℤ))
  (quantumFactorial ⌊b₀ + b₁ - b₂⌋₊ * quantumFactorial ⌊b₀ + b₂ - b₁⌋₊ *
    quantumFactorial ⌊b₁ + b₂ - b₀⌋₊ / quantumFactorial (⌊b₀ + b₁ + b₂⌋₊ + 1)) ^ (1 / 2 : ℂ)

end QuantumGroup
