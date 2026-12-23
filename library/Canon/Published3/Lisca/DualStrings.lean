/-
Dual strings of integers: the continued fractions of p / q and p / (p - q).
-/
import Canon.Published3.Lisca.ContinuedFraction

/-!
# Dual strings

The continued fractions with minus signs of `p / q` and `p / (p - q)` determine each other by
Riemenschneider's point rule.  Their strings are the weights of two linear plumbings whose
boundaries are the lens space `L(p, q)` with its two orientations.

## Main definitions

* `Published3.Lisca.IsDualPair a b`: the strings of `p / q` and of `p / (p - q)`.
* `Published3.Lisca.stringExcess a`: the sum of the `aᵢ - 3`.
-/

namespace Published3.Lisca

/-- Two strings of integers `a₁`, …, `aₙ ≥ 2` and `b₁`, …, `bₘ ≥ 2` are **dual**: for some coprime
integers `p > q ≥ 1` they are the strings of the continued fractions `p / q = [a₁, …, aₙ]⁻` and
`p / (p - q) = [b₁, …, bₘ]⁻`.

See more: lisca-lens-spaces-rational p.6
See more: greene-lens-space-realization p.47 -/
def IsDualPair (a b : List ℤ) : Prop :=
  (∀ x ∈ a, 2 ≤ x) ∧ (∀ x ∈ b, 2 ≤ x) ∧ ∃ p q : ℤ, 1 ≤ q ∧ q < p ∧ IsCoprime p q ∧
    negContFrac a = p / q ∧ negContFrac b = p / (p - q)

/-- The sum `∑ i, (aᵢ - 3)` of a string of integers: Lisca's invariant `I(S)` of the linear subsets
`S` with the squares `-a₁`, …, `-aₙ`.

See more: lisca-lens-spaces-rational p.6 -/
def stringExcess (a : List ℤ) : ℤ :=
  (a.map fun x => x - 3).sum

end Published3.Lisca
