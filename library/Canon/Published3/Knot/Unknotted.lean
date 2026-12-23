/-
Unknotted subsets of the 3-sphere.
-/
import Canon.Knot.Ambient
import Canon.Knot.SphereUnknot

/-!
# Unknots of the 3-sphere

A knot of the 3-sphere, given by its image, is unknotted when it can be moved onto a round circle
by an ambient isotopy of the sphere.

## Main definitions

* `Published3.IsUnknotted K`: the subset `K` of the 3-sphere is an unknot.
-/

namespace Published3

/-- A subset `K` of the 3-sphere is *unknotted*, a *trivial knot* or *unknot*, if it is ambient
isotopic (`Knot.AmbientIsotopic`) to the standard great circle `Knot.sphereUnknot`, the circle of
the points of the unit sphere of `ℝ⁴` whose last two coordinates vanish.

See more: hass-lagarias-pippenger-complexity p.2
See more: hass-lagarias-pippenger-complexity p.7
Convention: a knot is a subset of the 3-sphere, the one-point compactification of 3-space, and equivalence of knots is ambient isotopy through homeomorphisms, as on the second page; of the knots that lie in a plane the great circle is taken as the standard one, since they are all equivalent. -/
def IsUnknotted (K : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop :=
  Knot.AmbientIsotopic K Knot.sphereUnknot

end Published3
