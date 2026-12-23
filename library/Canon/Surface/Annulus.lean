/-
The standard orientation of the open annulus.
-/
import Canon.Surface.Torus
import Canon.Manifold3.MappingTorus
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# The oriented annulus

The open annulus is `Circle × ℝ`, the product of the counterclockwise circle and the line.

## Main definitions

* `Skein.annulusOrientation`: its orientation, circle first.
-/

open scoped Manifold

noncomputable section

namespace Skein

/-- The standard orientation of the open annulus `S¹ × ℝ`: the circle first, anticlockwise, then
the line, by increasing parameter.

See more: standard textbooks
Convention: circle first; exchanging the two factors, or turning over one of them, reverses this orientation. -/
def annulusOrientation : Manifold.Orientation ((𝓡 1).prod 𝓘(ℝ, ℝ)) (Circle × ℝ) :=
  Surface.circleOrientation.prod Manifold3.realLine

end Skein
