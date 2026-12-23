import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.BallSphere
import Mathlib.Topology.Constructions

/-!
# The real projective plane

The projective plane as a topological space: the two-sphere with opposite points identified.
-/

noncomputable section

open Metric

namespace Canon

/-- The antipodal equivalence relation on the unit sphere of `ℝ³`: two points are related when
they are equal or opposite.
-/
def AntipodalRel (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : Prop :=
  x = y ∨ x = -y

/-- The real projective plane: the unit sphere of `ℝ³` with each point identified with its
opposite, in the quotient topology.
-/
abbrev RealProjectivePlane : Type := Quot AntipodalRel

end Canon
