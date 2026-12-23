import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# Straightening covectors at a projection

The straight path from covectors to their composites with a projection is not seen by the
projection.  So it changes nothing that is read through the projection.

## Main definitions

* `TangleGeneral.Higher.straightLabels P t a`: the path of labels.

## Main results

* `TangleGeneral.Higher.mulVec_straightLabels`: the projection does not see it.
-/

open Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {n : ℕ} {P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}

/-- The straight path from covectors to their composites with a projection. -/
def straightLabels (P : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (t : ℝ)
    (a : Fin (n + 1) → Fin (n + 1) → ℝ) : Fin (n + 1) → Fin (n + 1) → ℝ :=
  fun i ↦ (1 - t) • a i + t • P *ᵥ a i

/-- The projection does not see the path. -/
theorem mulVec_straightLabels (hP : P * P = P) (t : ℝ) (a : Fin (n + 1) → Fin (n + 1) → ℝ)
    (i : Fin (n + 1)) : P *ᵥ straightLabels P t a i = P *ᵥ a i := by
  rw [straightLabels, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hP, ← add_smul,
    sub_add_cancel, one_smul]

end TangleGeneral.Higher
