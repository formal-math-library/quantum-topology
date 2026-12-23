/-
The boundary slopes of a knot that connected orientable surfaces realise.
-/
import Canon.Slope.BoundarySlopeSet

/-!
# Boundary slopes of orientable surfaces

A boundary slope of a knot `K` in the 3-sphere is often defined through connected orientable
surfaces only: `p/q` is a boundary slope when the exterior of `K` contains a connected, orientable,
incompressible and boundary-incompressible surface whose boundary circles represent `p[µ] + q[λ]`,
for the preferred meridian `µ` and longitude `λ`.  The set `Knot.boundarySlopes K` allows surfaces
that are one-sided or have several components, so it contains the set defined here.

## Main definition

* `Published3.orientableBoundarySlopes K`: the set of these slopes, a subset of `ℚ ∪ {∞}`.
-/

open scoped Manifold

namespace Published3

/-- The set `bs(K) ⊆ ℚ ∪ {∞}` of the boundary slopes of a knot `K` in the 3-sphere that are realised
by connected orientable surfaces.  A point `p/q`, with `∞ = 1/0`, belongs to it when the exterior of
`K` contains a connected, orientable, incompressible and boundary-incompressible surface `F`,
properly embedded, whose boundary is not empty and each of whose boundary circles represents
`p[µ] + q[λ]`, up to sign, in the homology of the boundary torus; here `µ` and `λ` are the preferred
meridian and longitude of `K`, and `p` and `q` are coprime.

See more: motegi-takata-slope-graph-knots p.1
See more: garoufalidis-jones-slopes p.2
Convention: the disc spanned by the unknot is allowed; orientable is read as two-sided, the same for a properly embedded surface of the exterior, which is orientable; all boundary circles of `F` represent the class that one does, since they are disjoint; the 3-sphere has its standard orientation. -/
def orientableBoundarySlopes
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Set (OnePoint ℚ) :=
  {s | ∃ (p q : ℤ) (T : Knot.Tube K) (F : Set ↥T.exterior), IsConnected F ∧
    Manifold3.IsTwoSided F ∧ T.IsSlopeSurface (Manifold.sphereOrientation 3) F p q ∧
      Slope.ofPair p q = s}

end Published3
