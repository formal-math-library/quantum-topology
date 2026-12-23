/-
The Kauffman bracket of a link diagram where the loop factor vanishes.
-/
import Canon.Diagram.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# The sum over the states with one circle

In the Kauffman bracket that is `1` on a circle, a state with `c` circles has the factor
`δ ^ (c - 1)`, where `δ = -A ^ 2 - A ^ (-2)`.  For `A ^ (-2) = i` the number `δ` is zero, and only
the states with one circle are left.

## Main definitions

* `Published3.oneCircleSum D`: the sum of `i ^ b` over the states of the diagram `D` with one
  circle, where `b` is the number of `B`-smoothings.
-/

namespace Published3

open Diagram

/-- The sum over the **states with one circle** of the link diagram `D` of `i ^ b`, where `b` is the
number of crossings with the `B`-smoothing; it is a Gaussian integer.

For a diagram with `n` crossings this is `A ^ (-n)` times the value of the Kauffman bracket, with
value `1` on a circle, at a number `A` with `A ^ (-2) = i`, where the factor `-A ^ 2 - A ^ (-2)` of
a disjoint circle vanishes.  Up to a root of unity it is the value of the Jones polynomial at
`t = -1`, so that its absolute value is the determinant of the link.

See more: dfkls-jones-polynomial-graphs p.9
Convention: the factor `A ^ n` of the source's state sum is left out, and of the two values of `A ^ (-2)` with `δ = 0` the one with `A ^ (-2) = i` is taken; the empty diagram, which has no circle, gets the value `0`. -/
def oneCircleSum (D : PD) : GaussianInt :=
  ∑ s : D.State with D.numCircles s = 1, ⟨0, 1⟩ ^ (Finset.univ.filter fun c => s c = true).card

end Published3
