/-
Homeomorphisms between knot complements in the 3-sphere that preserve orientation.
-/
import Canon.Topology.OrientationPreserving
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Defs

/-!
# Orientation-preserving homeomorphisms of knot complements

The 3-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 4)`.  A knot is identified with its
image, a subset `K` of the sphere, and its complement `Kᶜ` carries the subspace topology.  The
complement of a knot is an open subset of the sphere, so an orientation of the sphere restricts
to it.

## Main definitions

* `SphereKnot.ComplementPreserves h`: the homeomorphism `h` from the complement of `K` onto the
  complement of `K'` preserves the orientation that the two complements inherit from the sphere.
-/

open Metric

namespace SphereKnot

/-- A homeomorphism `h` from the complement of a subset `K` of the 3-sphere onto the complement
of a subset `K'` (in the source: `K` and `K'` are knots, and their complements are open
3-manifolds) is *orientation-preserving* if it respects the orientations that the two complements
inherit, as open subsets, from one orientation of the sphere.  This is the condition
`Sphere.IsOrientationPreserving` on `h`, a map between subsets of the unit sphere of `ℝ⁴`: it has
local degree one at every interior point of the complement of `K`, that is, at every point of the
complement when `K` is closed, as a knot is.

Reversing the orientation of the sphere reverses the orientation of both complements, so the
condition is the same for the two orientations of the sphere, and no orientation is an argument.

See more: purcell-hyperbolic-knot-theory p.14
Convention: stated for all subsets `K`, `K'` of the unit sphere of `ℝ⁴`; a knot is closed, so for the source's knots every point of the complement is tested, whereas for a subset that is not closed only the interior points of its complement are; respecting the inherited orientations is read as local degree one, which needs no choice of an orientation of the sphere. -/
def ComplementPreserves {K K' : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : ↥Kᶜ ≃ₜ ↥K'ᶜ) : Prop :=
  Sphere.IsOrientationPreserving h

end SphereKnot
