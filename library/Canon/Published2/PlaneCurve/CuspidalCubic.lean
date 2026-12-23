/-
The cuspidal cubic in the affine plane.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.Data.Set.Defs

/-!
# The cuspidal cubic

The cuspidal cubic is the plane curve with the equation `y² = x³`.  It has one singular point, a
cusp at the origin.  In suitable coordinates it is the set of the depressed cubic polynomials with a
multiple root.

## Main definitions

* `Published2.PlaneCurve.cuspidalCubic k`: the points of the curve over the field `k`.
-/

namespace Published2.PlaneCurve

/-- The *cuspidal cubic* in the affine plane over a field `k`: the set of the points `(x, y)` with
`y² = x³`.

See more: standard notion (Ranganathan, Eight Weeks of Algebraic Geometry, Example 9.2; McMullen, Riemann
Surfaces)
Convention: the curve is kept as the set of its points with coordinates in `k`; they are the points `(t², t³)`. -/
def cuspidalCubic (k : Type*) [Field k] : Set (k × k) :=
  {p | p.2 ^ 2 = p.1 ^ 3}

end Published2.PlaneCurve
