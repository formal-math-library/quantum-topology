/-
The types of the knots in the 3-sphere.
-/
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Topology.Knot.ConnectedSum

/-!
# Knot types of knots in the 3-sphere

The 3-sphere is space with one more point.  A knot in the sphere can be moved off this point, and
then is a knot of space, which is unique up to isotopy.  So the knots in the sphere have the same
types as the knots of space.

## Main definitions

* `Published2.Knot.sphereKnotType K`: the type of the knot `K` in the 3-sphere.
-/

open scoped Manifold

namespace Published2.Knot

/-- The **type of a knot** `K` in the 3-sphere: the type of a knot of `ℝ³` whose image in the sphere
is isotopic to `K`.  All such knots of `ℝ³` have the same type.

See more: ohtsuki-problems-invariants p.26
Convention: the knot is oriented; `ℝ³` is the sphere without its pole `(0, 0, 0, 1)`, through the inverse stereographic projection `Knot.stereoInv`. -/
noncomputable def sphereKnotType
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : KnotType :=
  (Knot.Link.exists_isotopic_toSphere K).choose.knotType

end Published2.Knot
