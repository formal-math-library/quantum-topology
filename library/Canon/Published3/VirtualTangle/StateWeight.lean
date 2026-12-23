/-
The weight of a state of a virtual tangle diagram.
-/
import Canon.Published3.VirtualTangle.Resolution
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# The weight of a state

A state sum adds up a weight over all states of a diagram.  In the Kauffman bracket the weight of a
state is a monomial in three variables: it records how many crossings get either smoothing and how
many closed curves there are once all crossings are smoothed.

## Main definition

* `Published3.VirtualTangleDiagram.stateWeight`: the weight of a state.
-/

namespace Published3.VirtualTangleDiagram

variable {k : ℕ}

/-- The **weight of a state** `s` of a virtual tangle diagram, for weights `u` and `v` of the two
smoothings of a crossing and a weight `δ` of a closed curve: the product `u ^ a * v ^ b * δ ^ c`,
where `s` gives the `A`-smoothing to `a` crossings and the `B`-smoothing to `b` crossings, and the
smoothed diagram has `c` closed curves. For `u = A`, `v = A⁻¹` and `δ = -A ^ 2 - A ^ (-2)` these are
the summands of the Kauffman bracket of a link diagram.

See more: standard textbooks
Convention: `s c = false` is the `A`-smoothing of the crossing `c`; every closed curve of the state gives a factor `δ`, so that a circle has the bracket `δ`; the bracket that is `1` on a circle has one factor less. -/
def stateWeight {R : Type*} [CommMonoid R] (D : VirtualTangleDiagram k) (u v δ : R)
    (s : Fin D.numCrossings → Bool) : R :=
  u ^ (Finset.univ.filter fun c => s c = false).card *
    v ^ (Finset.univ.filter fun c => s c = true).card * δ ^ (D.resolution s).loops

end Published3.VirtualTangleDiagram
