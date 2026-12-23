/-
The coefficients of the Kauffman bracket of a virtual tangle diagram.
-/
import Canon.Published3.VirtualTangle.StateWeight
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The coefficients of the Kauffman bracket of a tangle

When the crossings of a tangle diagram are smoothed and the closed curves are replaced by their
value, what is left of each state is a way to join the ends in pairs.  So the bracket of a tangle is
a linear combination of matchings of its ends.

## Main definition

* `Published3.VirtualTangleDiagram.bracketCoeff`: the coefficient of a matching.
-/

namespace Published3.VirtualTangleDiagram

variable {k : ℕ} {R : Type*} [CommSemiring R]

/-- The **coefficient of a matching** of the ends in the Kauffman bracket of a virtual tangle
diagram: the sum of the weights of those states whose arcs join the ends as the matching `σ` says.
Here `u` and `v` are the weights of the `A`-smoothing and of the `B`-smoothing of a crossing, and
`δ` is the value of a closed curve.  For `u = A`, `v = A⁻¹` and `δ = -A ^ 2 - A ^ (-2)` these sums
are the coefficients of the bracket.

See more: tuzun-sikora-jones-unknot p.10
Convention: a matching is given by the map that exchanges the two ends of each pair, and the sum is zero for other maps; the diagram may be virtual, and then matchings that cross may have a coefficient; the bracket of the empty diagram is `1` and that of a circle is `δ`. -/
def bracketCoeff (D : VirtualTangleDiagram k) (u v δ : R) (σ : Fin k → Fin k) : R :=
  ∑ s with D.stateMatching s = σ, D.stateWeight u v δ s

end Published3.VirtualTangleDiagram
