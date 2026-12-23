/-
The left, right and double degree of a monomial in the variables `x₁`, `x₂`, `y`.
-/
import Mathlib.Data.Finsupp.Defs

/-!
# Left, right and double degree

The skein algebra of the twice-punctured disc is the polynomial ring in three variables `x₁`,
`x₂`, `y`, the loops around the first hole, around the second hole and around both.  Lê attaches
three degrees to a monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂`: the left degree `a₁ + b`, the right
degree `a₂ + b` and the double degree `a₁ + a₂ + 2 b`, their sum.  The left degree counts the
crossings of a diagram of the monomial with an arc from the outer circle to the first hole, and
the right degree those with an arc from the second hole to the outer circle.

## Main definitions

* `Skein.TwicePuncturedDisc.leftDegree m`, `Skein.TwicePuncturedDisc.rightDegree m` and
  `Skein.TwicePuncturedDisc.doubleDegree m`: the three degrees of the monomial with exponents `m`.
-/

namespace Skein.TwicePuncturedDisc

/-- The left degree `a₁ + b` of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` in the three variables
`x₁`, `x₂`, `y`.

See more: le-roots-of-unity p.11
Convention: a monomial is given by its exponents `m : Fin 3 →₀ ℕ`, as in `MvPolynomial (Fin 3) R`, the variables `x₁`, `x₂`, `y` having the indices `0`, `1`, `2`; so `m 0 = a₁`, `m 1 = a₂` and `m 2 = b`. -/
def leftDegree (m : Fin 3 →₀ ℕ) : ℕ :=
  m 0 + m 2

/-- The right degree `a₂ + b` of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` in the three variables
`x₁`, `x₂`, `y`.

See more: le-roots-of-unity p.11
Convention: a monomial is given by its exponents `m : Fin 3 →₀ ℕ`, as in `MvPolynomial (Fin 3) R`, the variables `x₁`, `x₂`, `y` having the indices `0`, `1`, `2`; so `m 0 = a₁`, `m 1 = a₂` and `m 2 = b`. -/
def rightDegree (m : Fin 3 →₀ ℕ) : ℕ :=
  m 1 + m 2

/-- The double degree of the monomial `x₁ ^ a₁ * y ^ b * x₂ ^ a₂` in the three variables `x₁`,
`x₂`, `y`: the sum of its left degree `a₁ + b` and its right degree `a₂ + b`, which is
`a₁ + a₂ + 2 b`.

See more: le-roots-of-unity p.11
Convention: a monomial is given by its exponents `m : Fin 3 →₀ ℕ`, as in `MvPolynomial (Fin 3) R`, the variables `x₁`, `x₂`, `y` having the indices `0`, `1`, `2`; so `m 0 = a₁`, `m 1 = a₂` and `m 2 = b`. -/
def doubleDegree (m : Fin 3 →₀ ℕ) : ℕ :=
  leftDegree m + rightDegree m

end Skein.TwicePuncturedDisc
