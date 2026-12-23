import Canon.TangleGeneral.Higher.Proofs.Birth.SlopeCone

/-!
# Scaled rows

Positive factors on the rows of a span keep the span and the aligned forms, and the dual vectors
take the inverse factors.  When the rows of a slope take the inverse factors as well, all pairings
stay, so the allowed forms and the cones of axes do.  Thus the weights of the recorded vectors go
from the rows of a slope to the rows of the framing.

## Main results

* `TangleGeneral.Higher.rowProjection_diagonal_mul`: the span.
* `TangleGeneral.Higher.IsAlignedBirthForm.diagonal_mul`: the aligned forms.
* `TangleGeneral.Higher.isSlopeForm_diagonal_mul`, `mem_slopeCone_diagonal_mul`: **the slopes.**
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {i d : ℕ} {e : Fin (i + 1) → ℝ} {R B : Matrix (Fin (i + 1)) (Fin d) ℝ}

/-- Nonzero factors are invertible. -/
theorem isUnit_det_diagonal_of_pos (he : ∀ a, 0 < e a) : IsUnit (diagonal e).det := by
  rw [det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.2 fun a _ ↦ (he a).ne'

/-- **Factors of the rows keep the span.** -/
theorem rowProjection_diagonal_mul (he : ∀ a, 0 < e a) :
    rowProjection (diagonal e * B) = rowProjection B := by
  have hD := isUnit_det_diagonal_of_pos he
  rw [rowProjection, rowProjection, transpose_mul, diagonal_transpose,
    show diagonal e * B * (Bᵀ * diagonal e) = diagonal e * ((B * Bᵀ) * diagonal e) by
      simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  calc Bᵀ * diagonal e * ((diagonal e)⁻¹ * (B * Bᵀ)⁻¹ * (diagonal e)⁻¹) * (diagonal e * B) =
        Bᵀ * (diagonal e * (diagonal e)⁻¹) * (B * Bᵀ)⁻¹ *
          ((diagonal e)⁻¹ * diagonal e) * B := by simp only [Matrix.mul_assoc]
    _ = Bᵀ * (B * Bᵀ)⁻¹ * B := by
      rw [mul_nonsing_inv _ hD, nonsing_inv_mul _ hD, Matrix.mul_one, Matrix.mul_one]

/-- The scaled rows are independent. -/
theorem isUnit_det_diagonal_mul (he : ∀ a, 0 < e a) (hB : IsUnit (B * Bᵀ).det) :
    IsUnit (diagonal e * B * (diagonal e * B)ᵀ).det := by
  have hD := isUnit_det_diagonal_of_pos he
  rw [transpose_mul, diagonal_transpose,
    show diagonal e * B * (Bᵀ * diagonal e) = diagonal e * (B * Bᵀ) * diagonal e by
      simp only [Matrix.mul_assoc], det_mul, det_mul]
  exact (hD.mul hB).mul hD

/-- The scaled rows vanish where the rows do. -/
theorem diagonal_mul_mulVec_eq_zero_iff (he : ∀ a, 0 < e a) {w : Fin d → ℝ} :
    (diagonal e * B) *ᵥ w = 0 ↔ B *ᵥ w = 0 := by
  simp [funext_iff, ← mulVec_mulVec, mulVec_diagonal, (he _).ne']

/-- **Aligned forms stay aligned** for scaled rows. -/
theorem IsAlignedBirthForm.diagonal_mul {v : Fin d → ℝ} {H : Matrix (Fin d) (Fin d) ℝ}
    (h : IsAlignedBirthForm B v H) (he : ∀ a, 0 < e a) :
    IsAlignedBirthForm (diagonal e * B) v H := by
  have hc : ∀ c, (diagonal e * B)ᵀ *ᵥ c = Bᵀ *ᵥ (diagonal e *ᵥ c) := fun c ↦ by
    rw [transpose_mul, diagonal_transpose, mulVec_mulVec]
  exact ⟨h.symm, h.kernel,
    fun c w hw ↦ hc c ▸ h.orth _ _ ((diagonal_mul_mulVec_eq_zero_iff he).1 hw),
    fun c ↦ hc c ▸ h.neg _, fun w hw ↦ h.pos w ((diagonal_mul_mulVec_eq_zero_iff he).1 hw)⟩

/-- **The dual vectors take the inverse factors.** -/
theorem dualRow_diagonal_mul (he : ∀ a, 0 < e a) (b : Fin (i + 1)) :
    dualRow (diagonal e * B) b = (e b)⁻¹ • dualRow B b := by
  have hD := isUnit_det_diagonal_of_pos he
  have hsingle : (diagonal e)⁻¹ *ᵥ Pi.single b (1 : ℝ) = (e b)⁻¹ • Pi.single b 1 := by
    apply mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hD)
    rw [mulVec_mulVec, mul_nonsing_inv _ hD, one_mulVec, mulVec_smul]
    ext a
    rw [Pi.smul_apply, smul_eq_mul, mulVec_diagonal]
    rcases eq_or_ne a b with rfl | hab
    · simp [(he a).ne']
    · simp [Pi.single_eq_of_ne hab]
  rw [dualRow, dualRow, transpose_mul, diagonal_transpose,
    show diagonal e * B * (Bᵀ * diagonal e) = diagonal e * ((B * Bᵀ) * diagonal e) by
      simp only [Matrix.mul_assoc],
    Matrix.mul_inv_rev, Matrix.mul_inv_rev, mulVec_mulVec, ← mulVec_smul, ← mulVec_smul, ← hsingle]
  simp only [mulVec_mulVec]
  congr 1
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc Bᵀ, mul_nonsing_inv _ hD, Matrix.mul_one]

/-- **The slopes allow the same forms** when their rows take the inverse factors. -/
theorem isSlopeForm_diagonal_mul {H : Matrix (Fin d) (Fin d) ℝ} (h : IsSlopeForm R B H)
    (he : ∀ a, 0 < e a) : IsSlopeForm (diagonal e⁻¹ * R) (diagonal e * B) H := fun u hu hle ↦ by
  refine (h u hu hle).trans_eq ?_
  simp only [dotProduct, ← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply]
  exact Finset.sum_congr rfl fun a _ ↦ by
    field_simp [(he a).ne']

/-- **The cones of axes stay.** -/
theorem mem_slopeCone_diagonal_mul {v : Fin d → ℝ} (h : v ∈ slopeCone R B) (he : ∀ a, 0 < e a) :
    v ∈ slopeCone (diagonal e⁻¹ * R) (diagonal e * B) := by
  refine ⟨(rowProjection_diagonal_mul he).symm ▸ h.1, ?_, ?_⟩
  · rw [← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply]
    exact mul_pos (inv_pos.2 (he _)) h.2.1
  · rw [dualRow_diagonal_mul he, smul_dotProduct]
    exact smul_pos (inv_pos.2 (he _)) h.2.2

end TangleGeneral.Higher
