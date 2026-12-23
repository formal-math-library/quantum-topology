/-
The sawtooth function and the Dedekind–Rademacher sums.
-/
import Canon.NumberTheory.ArithmeticFunction.DedekindSum

/-!
# The sawtooth function and the Dedekind–Rademacher sums

Rademacher's generalisation of the Dedekind sum `s(h, k)`, in which the two sawtooth functions of
the sum are shifted against each other.

## Main definitions

* `Published3.sawtooth`: the sawtooth function `((x))`.
* `Published3.dedekindRademacherSum`: the sum `s(h, k; x, y)`.
-/

namespace Published3

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

/-- The **sawtooth function** `((x))`: it is `x - ⌊x⌋ - 1/2` when `x` is not an integer, and `0`
when `x` is an integer.

See more: ni-wu-cosmetic-surgeries-knots p.7
See more: gukov-manolescu-two-variable-series p.35
Convention: `x` may lie in any linearly ordered field with a floor function, such as `ℚ` or `ℝ`. -/
def sawtooth (x : α) : α := Int.sawtooth x

/-- The **Dedekind–Rademacher sum** `s(h, k; x, y) = ∑ ((h (μ + y) / k + x)) (((μ + y) / k))`, where
`μ` runs through the residues modulo `k`.  For `x = y = 0` it is the Dedekind sum `s(h, k)`.

See more: standard textbooks
Convention: the residues are `0, …, k - 1`, and for `k = 0` the sum is empty. -/
def dedekindRademacherSum (h : ℤ) (k : ℕ) (x y : α) : α :=
  ∑ μ ∈ Finset.range k, sawtooth (h * ((μ + y) / k) + x) * sawtooth ((μ + y) / k)

end Published3
