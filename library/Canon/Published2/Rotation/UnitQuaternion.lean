/-
The double covering of the rotation group of three-space by the unit quaternions.
-/
import Canon.Lemmas.Links2.Rotation.ConjMatrix
import Mathlib.Analysis.Normed.Field.UnitBall

/-!
# Rotations and unit quaternions

A unit quaternion `p` acts on the imaginary quaternions `x i + y j + z k`, a copy of the Euclidean
space of dimension three, by the rotation `q ↦ p q p̄`. Opposite unit quaternions have the same
rotation, and every rotation arises in this way: the 3-sphere of unit quaternions covers the
rotation group twice.

## Main definition

* `Published2.Rotation.ofUnitQuaternion`: the rotation of a unit quaternion, as a homomorphism.
-/

open scoped Quaternion

noncomputable section

namespace Published2.Rotation

/-- The **rotation of a unit quaternion** `p`: the matrix, in the basis `i`, `j`, `k`, of the
rotation `q ↦ p q p̄` of the space of imaginary quaternions. This is the double covering of the
rotation group `SO(3)` by the 3-sphere of unit quaternions.

See more: standard textbooks -/
def ofUnitQuaternion :
    Metric.sphere (0 : ℍ[ℝ]) 1 →* Matrix.specialOrthogonalGroup (Fin 3) ℝ where
  toFun p := ⟨conjMatrix p, conjMatrix_mem (norm_eq_of_mem_sphere p)⟩
  map_one' := Subtype.ext conjMatrix_one
  map_mul' p q := Subtype.ext (conjMatrix_mul p q)

end Published2.Rotation
