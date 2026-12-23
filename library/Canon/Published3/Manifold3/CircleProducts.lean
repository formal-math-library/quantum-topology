/-
The standard orientations of the 3-torus and of the product of the circle and the 2-sphere.
-/
import Canon.Manifold.Orientation.Sphere
import Canon.Surface.Torus

/-!
# Oriented products with the circle

The closed 3-manifolds `S¹ × S¹ × S¹` and `S¹ × S²`, with Mathlib's smooth structure of a product,
are oriented as products of oriented manifolds.

## Main definitions

* `Published3.threeTorusOrientation`: the standard orientation of the 3-torus.
* `Published3.circleSphereOrientation`: the standard orientation of `S¹ × S²`.
-/

open scoped Manifold

noncomputable section

namespace Published3

/-- The **standard orientation of the 3-torus** `S¹ × S¹ × S¹`: the product of the counterclockwise
orientations of its three circles, in their order.

See more: standard textbooks -/
def threeTorusOrientation :
    Manifold.Orientation ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (Circle × Circle × Circle) :=
  Surface.circleOrientation.prod (Surface.circleOrientation.prod Surface.circleOrientation)

/-- The **standard orientation of** `S¹ × S²`: the product of the counterclockwise orientation of
the circle and the standard orientation of the unit sphere of `ℝ³`, that of the boundary of the unit
ball.

See more: standard textbooks
Convention: the circle factor comes first; as the sphere has even dimension, the other order gives the same orientation. -/
def circleSphereOrientation : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
    (Circle × Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Surface.circleOrientation.prod (Manifold.sphereOrientation 2)

end Published3
