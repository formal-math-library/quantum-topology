import Canon.CobordismGeneral.Values.Proofs.Forced.MirroredRegion
import Canon.TangleGeneral.Generation.Proofs.Pair.Mirrored
import Canon.TangleGeneral.Values.Proofs.ForcedUnits.AlignedBirths

/-!
# The faces of the cube read backwards in the second last direction

Reading a face of the cube backwards in the direction before the last reflects the face of the
plane of the last two directions.

## Main results

* `TangleGeneral.Values.lastFace_spannedFace_revMap`: **the last two directions are reflected.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open CobordismGeneral.Generation (cubePairIndex lastFace)
open CobordismGeneral.Values (revMap)
open TangleGeneral.Generation (axisIndex spannedFace)

noncomputable section

namespace TangleGeneral.Values

variable {j : ℕ}

/-- The last two directions of a face read backwards: the reflected face. -/
theorem lastFace_spannedFace_revMap {K : Fin (j + 2) → SimplexCategory}
    (g : K ⟶ cubePairIndex j) :
    lastFace j (spannedFace (revMap (axisIndex j) g)) =
      reflectFace 0 (lastFace j (spannedFace g)) := by
  rw [← Generation.lastFace_reflectFace]
  exact congrArg (lastFace j) (labelledFace_revOp_map (axisIndex j) (J := op K) g.op)

end TangleGeneral.Values

end
