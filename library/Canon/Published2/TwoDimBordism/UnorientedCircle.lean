/-
The circle in the unoriented two-dimensional bordism category.
-/
import Canon.Bordism.Unoriented.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The unoriented circle

Two-dimensional field theories without orientations are determined by their values on the circle,
the unit circle of the complex plane as a closed manifold, and on a few bordisms between unions of
circles.  The reflection of the circle, which the oriented theory does not see, is one of its
automorphisms.

## Main definitions

* `Published2.TwoDimBordism.unorientedCircle`: the circle as an object of the unoriented bordism
  category.
-/

namespace Published2.TwoDimBordism

/-- The **circle** as an object of the unoriented two-dimensional bordism category: the unit circle
of the complex plane with its smooth structure and without an orientation.

See more: standard textbooks -/
noncomputable def unorientedCircle : Unoriented.BordismB.ClosedManifold 1 where
  carrier := Circle

end Published2.TwoDimBordism
