/-
Closed convex hulls in hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace

/-!
# Closed convex hulls in hyperbolic 3-space

Two points `p` and `q` of hyperbolic 3-space are the ends of one geodesic segment, which consists
of the points `x` with `d(p, x) + d(x, q) = d(p, q)`.  A subset is convex when it contains the
geodesic segment between any two of its points.

## Main definitions

* `Published3.Hyperbolic.closedConvexHull S`: the closed convex hull of the set `S`.
-/

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The **closed convex hull** of a subset `S` of hyperbolic 3-space: the least closed convex
subset that contains `S`, where a subset is convex when it contains every point `x` with
`d(p, x) + d(x, q) = d(p, q)` for two of its points `p` and `q`, that is, the geodesic segment
from `p` to `q`.  For three points it is the geodesic triangle with these corners.

See more: standard textbooks -/
def closedConvexHull (S : Set UpperHalfSpace) : Set UpperHalfSpace :=
  ⋂₀ {C | S ⊆ C ∧ IsClosed C ∧
    ∀ p ∈ C, ∀ q ∈ C, ∀ x, dist p x + dist x q = dist p q → x ∈ C}

end Published3.Hyperbolic
