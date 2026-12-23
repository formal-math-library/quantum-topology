import Canon.TangleGeneral.Higher.Proofs.Morse.Straight.Slope

/-!
# The scales of restricted slopes

Slopes composed with an orthogonal projection which keeps the span of the rows pair as before on
this span and are no longer elsewhere.  So the models allowed at the scale of the slopes are
allowed at that of the restricted ones.

## Main results

* `TangleGeneral.Higher.symmPairing_mul_of_fixed`: the pairing on the span stays.
* `TangleGeneral.Higher.slopeScale_le_slopeScale_mul`: **the scale does not fall.**
-/

open Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ} {B : Matrix (Fin j) (Fin d) ℝ} {P : Matrix (Fin d) (Fin d) ℝ}

/-- A projection keeping the span keeps the pairing on it. -/
theorem symmPairing_mul_of_fixed (hB : P * Bᵀ = Bᵀ) (R : Matrix (Fin j) (Fin d) ℝ) :
    symmPairing (R * P) B = symmPairing R B := by
  simp only [symmPairing, Matrix.mul_assoc, ← Matrix.mul_assoc P, hB]

/-- Slopes restricted by an orthogonal projection are no longer. -/
theorem sum_sq_mul_le (hsymm : Pᵀ = P) (hP : P * P = P) (R : Matrix (Fin j) (Fin d) ℝ) :
    ∑ a, ∑ b, (R * P) a b ^ 2 ≤ ∑ a, ∑ b, R a b ^ 2 := by
  refine Finset.sum_le_sum fun a _ ↦ ?_
  set r : Fin d → ℝ := R a
  have he : (R * P) a = P *ᵥ r := by
    rw [← vecMul_transpose, hsymm]
    exact funext fun b ↦ rfl
  have horth : P *ᵥ r ⬝ᵥ (r - P *ᵥ r) = 0 := by
    rw [dotProduct_sub, dotProduct_comm (P *ᵥ r) (P *ᵥ r), dotProduct_mulVec, ← mulVec_transpose,
      hsymm, mulVec_mulVec, hP, sub_self]
  have hsum : ∀ x : Fin d → ℝ, ∑ b, x b ^ 2 = x ⬝ᵥ x := fun x ↦ by simp [dotProduct, sq]
  calc ∑ b, (R * P) a b ^ 2 = P *ᵥ r ⬝ᵥ P *ᵥ r := by rw [hsum, he]
    _ ≤ P *ᵥ r ⬝ᵥ P *ᵥ r + (r - P *ᵥ r) ⬝ᵥ (r - P *ᵥ r) :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
    _ = r ⬝ᵥ r := by
        conv_rhs => rw [← add_sub_cancel (P *ᵥ r) r]
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm (r - P *ᵥ r) (P *ᵥ r),
          horth, add_zero, zero_add]
    _ = ∑ b, r b ^ 2 := (hsum r).symm

/-- **Restricted slopes allow the scale of the slopes**, when the projection keeps the span of the
rows. -/
theorem slopeScale_le_slopeScale_mul {ι : Type*} [Fintype ι]
    (R : ι → Matrix (Fin j) (Fin d) ℝ) (hsymm : Pᵀ = P) (hP : P * P = P) (hB : P * Bᵀ = Bᵀ) :
    slopeScale R B ≤ slopeScale (fun i ↦ R i * P) B := by
  refine inv_anti₀ (add_pos_of_pos_of_nonneg one_pos
    (Finset.sum_nonneg fun _ _ ↦ slopeBound_nonneg)) (add_le_add le_rfl ?_)
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [slopeBound, slopeBound, symmPairing_mul_of_fixed hB]
  exact mul_le_mul_of_nonneg_left (sum_sq_mul_le hsymm hP (R i))
    (mul_nonneg (by norm_num) (sq_nonneg _))

end TangleGeneral.Higher

end
