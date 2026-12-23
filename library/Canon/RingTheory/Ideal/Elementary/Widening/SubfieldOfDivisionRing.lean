import Canon.RingTheory.Ideal.Elementary
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Quaternion

namespace IdealElementaryWidening

/-- The subfield `⊤` of the division ring `ℍ[ℚ]` holds `i = ⟨0, 1, 0, 0⟩` and `j = ⟨0, 0, 1, 0⟩`;
and `ℍ[ℚ]` is not commutative: `i j ≠ j i`. -/
theorem subfield_top_quaternion :
    (show Quaternion ℚ from ⟨0, 1, 0, 0⟩) ∈ (⊤ : Subfield (Quaternion ℚ)) ∧
      (show Quaternion ℚ from ⟨0, 0, 1, 0⟩) ∈ (⊤ : Subfield (Quaternion ℚ)) ∧
      (show Quaternion ℚ from ⟨0, 1, 0, 0⟩) * (show Quaternion ℚ from ⟨0, 0, 1, 0⟩) ≠
        (show Quaternion ℚ from ⟨0, 0, 1, 0⟩) * (show Quaternion ℚ from ⟨0, 1, 0, 0⟩) := by
  refine ⟨Subfield.mem_top _, Subfield.mem_top _, fun h => ?_⟩
  have h3 := congrArg QuaternionAlgebra.imK h
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at h3
  norm_num at h3

end IdealElementaryWidening
