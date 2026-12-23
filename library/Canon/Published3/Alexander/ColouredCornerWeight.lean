/-
The weights of the corners of a crossing in the state sum of a coloured link.
-/
import Canon.BorderedKnot.Crossing
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.Ring.Units

/-!
# Weights of the corners of a coloured crossing

In Kauffman's description of the Alexander polynomial a state of a diagram picks a corner at
every crossing and contributes the product of their weights.  For a link whose components have
variables of their own, the weight depends on the colours of both strands of the crossing.

## Main definitions

* `Published3.colouredCornerWeight`: the weight of a corner.
-/

namespace Published3

variable {R : Type*} [CommRing R]

/-- The weight of a corner of a crossing of sign `ε` in the state sum of the Conway potential
function of a coloured link.  Both strands run upwards: the one from the bottom left has the
variable `u²` and the one from the bottom right has the variable `v²`.  At a positive crossing
the corners north, south, west and east weigh `-u⁻¹v⁻¹`, `uv`, `u⁻¹v` and `uv⁻¹`, and at a
negative one these units are inverted.

Original citation: Kauffman, Formal Knot Theory.
See more: standard notion (Sato, On the Conway potential function introduced by Kauffman, arXiv:1103.2449,
Sections 1-2; Zibrowius, Kauffman states and Heegaard diagrams for tangles, arXiv:1601.04915,
Section 1)
Convention: the variables are those of the potential function, whose squares are the variables of the Alexander polynomial; square roots of them make every weight a monomial, and the state sum is the potential function times `x - x⁻¹` for the variable `x` of the marked edge. -/
def colouredCornerWeight (ε : ℤˣ) (u v : Rˣ) : BorderedKnot.Corner → Rˣ
  | .north => -(u * v) ^ (-(ε : ℤ))
  | .south => (u * v) ^ (ε : ℤ)
  | .west => (v / u) ^ (ε : ℤ)
  | .east => (u / v) ^ (ε : ℤ)

end Published3
