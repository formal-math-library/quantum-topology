/-
The Weyl denominator of the special unitary group.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Finset.Fin

/-!
# The Weyl denominator of `SU(n)`

The diagonal matrices with entries `exp (2πi t₁), …, exp (2πi tₙ)` form the maximal torus of the
unitary group, and the positive roots take the values `2πi (tᵢ - tⱼ)`, `i < j`, on it.

## Main definition

* `Published3.weylDenominator t`: the Weyl denominator at such a diagonal matrix.
-/

namespace Published3

/-- The **Weyl denominator** of `SU(n)` at the diagonal matrix with the entries `exp (2πi tⱼ)`: the
product of `2 sin (π (tᵢ - tⱼ))` over the positive roots, that is, over the pairs `i < j`.  Up to a
power of `i` this is the product of `exp (α / 2) - exp (-α / 2)` over the positive roots `α`, and
its square is the density in Weyl's integration formula.

See more: standard notion (Weyl denominator)
Convention: the factors are real, `2 sin (π (tᵢ - tⱼ))` in place of `exp (α / 2) - exp (-α / 2)`, which is `i` times this number; the sum of the `tⱼ` need not be an integer, so that it is also the denominator of `U(n)`. -/
noncomputable def weylDenominator {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, 2 * Real.sin (Real.pi * (t i - t j))

end Published3
