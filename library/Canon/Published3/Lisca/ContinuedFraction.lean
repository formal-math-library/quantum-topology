/-
Continued fractions with minus signs.
-/
import Canon.GukovManolescu.Plumbing

/-!
# Continued fractions with minus signs

The lens space `L(p, q)` bounds the linear plumbing whose weights are the entries of the continued
fraction of `p / q` with minus signs.

## Main definitions

* `Published3.Lisca.negContFrac a`: the continued fraction `[a₁, …, aₙ]⁻`.
-/

namespace Published3

namespace Lisca

/-- The continued fraction with minus signs `[a₁, …, aₙ]⁻ = a₁ - 1/(a₂ - 1/(⋯ - 1/aₙ))`, also named
after Hirzebruch and Jung.

See more: lisca-lens-spaces-rational p.6
Convention: the source's entries are at least `2`; for other integers the value is computed with `1/0 = ∞` and `a - 1/∞ = a`, and a value `∞`, also that of the empty list, is written `0`. -/
def negContFrac (a : List ℤ) : ℚ :=
  Plumbing.chainFraction a

end Lisca

end Published3
