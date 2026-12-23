import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Order.Interval.Finset.Fin

/-!
# Weights of the general linear group and Weyl's dimension formula

The irreducible representation of `GL_n` with the highest weight `λ = (λ_1 ≥ ⋯ ≥ λ_n)` belongs to
the strictly decreasing vector `γ = λ + δ`, where `δ = (n - 1, …, 1, 0)`.

## Main definitions

* `Published2.GlWeight.staircase n`: the vector `δ`.
* `Published2.GlWeight.weylDimension γ`: the dimension given by Weyl's formula.
-/

namespace Published2.GlWeight

/-- The **staircase** `δ = (n - 1, n - 2, …, 1, 0)`: half the sum of the positive roots of `GL_n`,
up to the same number in all places.

See more: standard textbooks -/
def staircase (n : ℕ) (i : Fin n) : ℕ :=
  n - 1 - i

/-- **Weyl's dimension formula** for `GL_n`: the number `∏ i < j, (γ_i - γ_j) / (δ_i - δ_j)` for a
vector `γ` of integers, where `δ` is the staircase. If `γ = λ + δ` with `λ` a dominant weight, it is
the dimension of the irreducible representation with the highest weight `λ`.

See more: standard textbooks
Convention: `γ` is the sum `λ + δ`, and any vector of integers is allowed; the number changes sign when two entries of `γ` are exchanged and is `0` when two of them are equal. -/
def weylDimension {n : ℕ} (γ : Fin n → ℤ) : ℚ :=
  ∏ i, ∏ j > i, (γ i - γ j) / (staircase n i - staircase n j)

end Published2.GlWeight
