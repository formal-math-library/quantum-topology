/-
The Kauffman bracket of a tangle with four ends, as a pair.
-/
import Canon.Published3.VirtualTangle.BracketCoeff
import Canon.Published3.VirtualTangle.PlaneTangle

/-!
# The Kauffman bracket of a tangle with four ends

When the crossings of a tangle diagram with four ends are smoothed and the closed curves are taken
out, only the infinity tangle and the zero tangle are left.  So the bracket of the diagram is a
combination of these two, and it is given by a pair of coefficients.

## Main definitions

* `Published3.VirtualTangleDiagram.IsBracketPair`: the bracket of a diagram is a given pair.
-/

namespace Published3.VirtualTangleDiagram

/-- The **Kauffman bracket of a tangle** diagram `D` with four ends is the pair `(a, b)`: it is `a`
times the infinity tangle plus `b` times the zero tangle, `⟨D⟩ = a ⟨∞⟩ + b ⟨0⟩`. The two sides are
combinations of matchings of the ends, and they are compared by the coefficients of all matchings.
The weights of the two smoothings of a crossing are `u` and `v`, and `δ` is the value of a closed
curve; in the source they are `A`, `A⁻¹` and `-A ^ 2 - A ^ (-2)`.

See more: tuzun-sikora-jones-unknot p.4
See more: tuzun-sikora-jones-unknot p.5
Convention: the first coefficient is that of the infinity tangle, as in the source's formula for the sum of two tangles; a diagram with virtual crossings need not have such a pair. -/
def IsBracketPair {R : Type*} [CommSemiring R] (D : VirtualTangleDiagram 4) (u v δ a b : R) : Prop :=
  ∀ σ, D.bracketCoeff u v δ σ =
    a * inftyTangle.bracketCoeff u v δ σ + b * zeroTangle.bracketCoeff u v δ σ

end Published3.VirtualTangleDiagram
