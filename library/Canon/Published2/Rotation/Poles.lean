/-
The poles of a group of rotations of three-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The poles of a rotation group

The axis of a rotation of Euclidean three-space other than the identity meets the unit sphere in two
points, the poles of the rotation. The poles of the elements of a finite group of rotations are
permuted by the group, and counting them leads to the classification of these groups.

## Main definition

* `Published2.Rotation.poles G`: the poles of the group `G`.
-/

namespace Published2.Rotation

/-- The **poles** of a group `G` of rotations of Euclidean three-space: the unit vectors that some
rotation in `G` other than the identity keeps fixed.

See more: Arapura, Algebra notes, Chapter 14: Finite subgroups of the rotation group, Proof of Theorem
14.2
Convention: the group need not be finite. -/
def poles (G : Subgroup (Matrix.specialOrthogonalGroup (Fin 3) ℝ)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ ∃ g ∈ G, g ≠ 1 ∧ g.1.toEuclideanLin x = x}

end Published2.Rotation
