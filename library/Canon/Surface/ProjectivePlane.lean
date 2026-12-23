/-
The projective plane, as a property of a topological space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Maps.Basic

/-!
# The projective plane

The real projective plane is the quotient of the 2-sphere in which antipodal points are
identified.  It is fixed up to homeomorphism only, so the notion of this file is a property of a
topological space.

## Main definitions

* `Surface.IsProjectivePlane X`: `X` is a quotient of the unit sphere of `ℝ³` in which exactly
  the antipodal points are identified.
-/

open Topology

namespace Surface

/-- A topological space `X` is a *projective plane* if it is a quotient of the 2-sphere in which
antipodal points are identified: there is a quotient map from the unit sphere of `ℝ³` onto `X`
under which two points have the same image exactly when they are equal or antipodal.

See more: clay-rolfsen-ordered-groups p.32
Convention: the projective plane is a space fixed up to homeomorphism, so this is a property of a topological space; the 2-sphere is the unit sphere of `EuclideanSpace ℝ (Fin 3)`. -/
def IsProjectivePlane (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → X,
    IsQuotientMap q ∧ ∀ v w, q v = q w ↔ v = w ∨ v = -w

end Surface
