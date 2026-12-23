import Canon.Lemmas.TangleGeneral.PlanePush
import Canon.TangleGeneral.FramedFunctions.Proofs.PathFrame
import Canon.TangleGeneral.Higher.Proofs.Cap.Turns

/-!
# The vertical vector of cap turns

The vertical vector, which the first planes of cap turns hold, is a unit vector.
-/

open Module HigherTangle TangleGeneral.Continuous
open TangleGeneral.FramedFunctions (timeBasis apply_timeBasis continuous_pathProj)
open scoped unitInterval RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The vertical vector is a unit vector. -/
theorem norm_verticalVector : ‖verticalVector k n‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, inner_verticalVector]
  simp [verticalVector, lastUnit]

end TangleGeneral.Higher
