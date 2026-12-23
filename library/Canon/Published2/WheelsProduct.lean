/-
The wheels elements of all components of a link.
-/
import Canon.Lemmas.Jacobi.WheelsPairing.Series

/-!
# The product of the wheels elements at several colours

In the Kontsevich integral of a link the legs of open Jacobi diagrams are coloured by the
components. The wheels element `Ω` can be taken at each of the colours. Up to a constant factor, the
product over all colours relates the wheeled Kontsevich integral of a link to the version of the
integral that is used for surgery on the link.

## Main definitions

* `Published2.WheelsProduct.series k p`: the product of the wheels elements at `p` colours.
-/

namespace Published2.WheelsProduct

open Jacobi

/-- The *product of the wheels elements* `Ω_x` over the `p` colours `x`: a series of open Jacobi
diagrams with coloured legs, over a field `k` of characteristic zero. The factor `Ω_x` is the wheels
element `Ω = exp (∑ b_{2n} w_{2n})` with all its legs of the colour `x`.

See more: bar-natan-lawrence-rational-surgery-formula p.48
Convention: the colours are the numbers from `0` to `p - 1`; the product is the disjoint union of diagrams. -/
noncomputable def series (k : Type*) [Field k] [CharZero k] (p : ℕ) :
    GradedCompletion (TangleSpace.degreePart k (colourKinds p)) :=
  ((List.finRange p).map (wheelsColour k)).prod

end Published2.WheelsProduct
