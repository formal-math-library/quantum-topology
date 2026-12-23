import Canon.Hyperbolic.Geodesic

/-!
# The projection of hyperbolic space to a geodesic line

For every point of hyperbolic 3-space there is exactly one point of a given geodesic line that is
nearest to it, the foot of the perpendicular.

## Main definitions

* `Published2.Hyperbolic.geodesicProjection L`: the projection to the geodesic line `L`.
-/

namespace Published2.Hyperbolic

open _root_.Hyperbolic

/-- The **closest-point projection** of hyperbolic 3-space to the geodesic line `L`, also called the
orthogonal projection: a point `p` goes to the point of `L` at the least distance from `p`.  There
is exactly one such point.

See more: masur-minsky-geometry-complex-curves p.9
See more: thurston-gt3m-notes p.190
Convention: dimension three; the second source retracts to any convex hull, and a geodesic line is the convex hull of two points at infinity. -/
noncomputable def geodesicProjection (L : {L : Set UpperHalfSpace // IsGeodesicLine L})
    (p : UpperHalfSpace) : UpperHalfSpace :=
  @Classical.epsilon _ ⟨p⟩ fun q => q ∈ L.1 ∧ ∀ r ∈ L.1, dist p q ≤ dist p r

end Published2.Hyperbolic
