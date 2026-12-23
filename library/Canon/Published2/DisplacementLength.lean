/-
The displacement length of an element of `SL(2, ℝ)` acting on the upper half-plane.
-/
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.Complex.UpperHalfPlane.MoebiusAction

/-!
# The displacement length

The group `SL(2, ℝ)` acts by isometries on the hyperbolic plane, here the upper half-plane `ℍ`.
An element moves the points by different distances, and the infimum of these distances is its
displacement length, or translation length.  It is positive exactly for the hyperbolic elements,
those whose trace has absolute value greater than `2`.  A hyperbolic element translates the points
of its axis by this length `l`, and the absolute value of its trace is `2 cosh (l / 2)`.

## Main definition

* `Published2.displacementLength A`: the displacement length of `A`.
-/

open scoped UpperHalfPlane MatrixGroups

namespace Published2

/-- The *displacement length*, or translation length, of an element `A` of `SL(2, ℝ)`: the infimum
of the hyperbolic distances between a point `z` of the upper half-plane and its image `A • z`.

See more: goldman-invariant-functions p.10 ; goldman-invariant-functions p.11 -/
noncomputable def displacementLength (A : SL(2, ℝ)) : ℝ :=
  ⨅ z : ℍ, dist z (A • z)

end Published2
