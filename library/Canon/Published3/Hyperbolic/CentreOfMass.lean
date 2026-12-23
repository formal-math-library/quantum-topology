/-
The centre of mass of finitely many points of hyperbolic space.
-/
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The hyperbolic centre of mass

Finitely many points of hyperbolic space, as vectors of the hyperboloid in Minkowski space, have a
sum in the future cone, and the ray of the sum meets the hyperboloid in their centre of mass.  In
the projective model, the open unit ball, this is a Euclidean centre of mass with other weights.

## Main definitions

* `Published3.KleinModel.centreOfMass s`: the centre of mass of the finite set `s` of points of the
  projective model.
-/

namespace Published3.KleinModel

/-- The **hyperbolic centre of mass** of a finite set `s` of points of hyperbolic space, in the
projective model, the open unit ball of a Euclidean space `E`.  It is the point on the ray of the
sum of the points of `s`, taken as vectors of the hyperboloid.  The vector of `x` has the time
coordinate `1 / √(1 - ‖x‖²)`, and so the centre is the Euclidean centre of mass with these weights.
For two points it is the midpoint of the geodesic segment between them.

See more: standard textbooks
Convention: points outside the open unit ball have weight zero, and the centre of the empty set is `0`. -/
noncomputable def centreOfMass {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset E) : E :=
  s.centerMass (fun x => (√(1 - ‖x‖ ^ 2))⁻¹) id

end Published3.KleinModel
