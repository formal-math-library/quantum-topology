import Canon.TangleGeneral.Higher.Proofs.Birth.SlopeCone
import Canon.TangleGeneral.Higher.Proofs.Birth.StraightClass

/-!
# Aligned forms of a plane on all coordinates

Along an isometric frame of a plane an aligned form, extended by the standard form on the
orthogonal complement, is aligned on all coordinates with the rows and the axis carried along, and
a slope which vanishes on the complement allows it with the same cone.  The span is that of the
only negative projection of its rank.

## Main results

* `TangleGeneral.Higher.IsAlignedBirthForm.extendFrame`, `IsSlopeForm.extendFrame`,
  `mem_slopeCone_extendFrame`: **the extension.**
* `TangleGeneral.Higher.isNegativeProjection_extendFrame`: its negative projection.
* `TangleGeneral.Higher.IsAlignedBirthForm.exists_pos_smul_of_kernel`: the axis is the kernel.
-/

open Matrix Set CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {i m d : ℕ} {B R : Matrix (Fin (i + 1)) (Fin m) ℝ} {H : Matrix (Fin m) (Fin m) ℝ}
  {v : Fin m → ℝ} {E : Matrix (Fin d) (Fin m) ℝ}

/-- The form extended along a frame by the standard one on the complement. -/
def extendForm (E : Matrix (Fin d) (Fin m) ℝ) (H : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  E * H * Eᵀ + (1 - E * Eᵀ)

/-- It restricts to the form. -/
theorem transpose_mul_extendForm_mul (hE : Eᵀ * E = 1) (H : Matrix (Fin m) (Fin m) ℝ) :
    Eᵀ * extendForm E H * E = H := by
  calc Eᵀ * extendForm E H * E = Eᵀ * E * H * (Eᵀ * E) + (Eᵀ * E - Eᵀ * E * (Eᵀ * E)) := by
        simp only [extendForm, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one, Matrix.mul_assoc]
    _ = H := by simp [hE]

/-- The span of rows carried along a frame. -/
theorem rowProjection_mul_transpose (hE : Eᵀ * E = 1) (B : Matrix (Fin (i + 1)) (Fin m) ℝ) :
    rowProjection (B * Eᵀ) = E * rowProjection B * Eᵀ := by
  rw [rowProjection, rowProjection, transpose_mul, transpose_transpose,
    show B * Eᵀ * (E * Bᵀ) = B * (Eᵀ * E) * Bᵀ by simp only [Matrix.mul_assoc], hE, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

/-- The rows carried along are independent. -/
theorem isUnit_det_mul_transpose_frame (hE : Eᵀ * E = 1) (hB : IsUnit (B * Bᵀ).det) :
    IsUnit (B * Eᵀ * (B * Eᵀ)ᵀ).det := by
  rwa [transpose_mul, transpose_transpose,
    show B * Eᵀ * (E * Bᵀ) = B * (Eᵀ * E) * Bᵀ by simp only [Matrix.mul_assoc], hE, Matrix.mul_one]

/-- The dual vectors are carried along. -/
theorem dualRow_mul_transpose (hE : Eᵀ * E = 1) (b : Fin (i + 1)) :
    dualRow (B * Eᵀ) b = E *ᵥ dualRow B b := by
  rw [dualRow, dualRow, transpose_mul, transpose_transpose,
    show B * Eᵀ * (E * Bᵀ) = B * (Eᵀ * E) * Bᵀ by simp only [Matrix.mul_assoc], hE, Matrix.mul_one,
    ← mulVec_mulVec]

/-- Vectors of the plane go back. -/
theorem transpose_mulVec_frame_mulVec (hE : Eᵀ * E = 1) (y : Fin m → ℝ) : Eᵀ *ᵥ (E *ᵥ y) = y := by
  rw [mulVec_mulVec, hE, one_mulVec]

/-- The values of the extended form split. -/
theorem dotProduct_extendForm_mulVec (H : Matrix (Fin m) (Fin m) ℝ) (u w : Fin d → ℝ) :
    u ⬝ᵥ extendForm E H *ᵥ w =
      (Eᵀ *ᵥ u) ⬝ᵥ H *ᵥ (Eᵀ *ᵥ w) + (u ⬝ᵥ w - (Eᵀ *ᵥ u) ⬝ᵥ (Eᵀ *ᵥ w)) := by
  simp only [extendForm, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_add,
    dotProduct_sub, dotProduct_mulVec u E, ← mulVec_transpose]

/-- A vector is not shorter than its part in the plane, and longer unless it lies there. -/
theorem dotProduct_transpose_mulVec_le (hE : Eᵀ * E = 1) (u : Fin d → ℝ) :
    (Eᵀ *ᵥ u) ⬝ᵥ (Eᵀ *ᵥ u) ≤ u ⬝ᵥ u ∧
      ((Eᵀ *ᵥ u) ⬝ᵥ (Eᵀ *ᵥ u) = u ⬝ᵥ u → E *ᵥ (Eᵀ *ᵥ u) = u) := by
  set w := u - E *ᵥ (Eᵀ *ᵥ u) with hw
  have hs : w ⬝ᵥ w = u ⬝ᵥ u - (Eᵀ *ᵥ u) ⬝ᵥ (Eᵀ *ᵥ u) := by
    simp only [hw, sub_dotProduct, dotProduct_sub, dotProduct_mulVec _ E, ← mulVec_transpose,
      dotProduct_comm (E *ᵥ (Eᵀ *ᵥ u)) u, mulVec_sub, transpose_mulVec_frame_mulVec hE, sub_self,
      zero_dotProduct]
    ring
  have h0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (w a)
  exact ⟨by linarith, fun e ↦ (sub_eq_zero.1 (dotProduct_self_eq_zero.1 (hs.trans (by
    rw [e, sub_self])))).symm⟩

/-- **An aligned form extends to an aligned form.** -/
theorem IsAlignedBirthForm.extendFrame (h : IsAlignedBirthForm B v H) (hE : Eᵀ * E = 1) :
    IsAlignedBirthForm (B * Eᵀ) (E *ᵥ v) (extendForm E H) := by
  have hc : ∀ c, (B * Eᵀ)ᵀ *ᵥ c = E *ᵥ (Bᵀ *ᵥ c) := fun c ↦ by
    rw [transpose_mul, transpose_transpose, mulVec_mulVec]
  have hdot : ∀ y y', (E *ᵥ y) ⬝ᵥ (E *ᵥ y') = y ⬝ᵥ y' := fun y y' ↦ by
    rw [dotProduct_mulVec, ← mulVec_transpose, transpose_mulVec_frame_mulVec hE]
  refine ⟨by simp [extendForm, transpose_mul, h.symm, Matrix.mul_assoc], ?_, fun c w hw ↦ ?_,
    fun c hne hv ↦ ?_, fun w hw hne ↦ ?_⟩
  · simp [extendForm, add_mulVec, sub_mulVec, ← mulVec_mulVec, transpose_mulVec_frame_mulVec hE,
      h.kernel]
  · rw [← mulVec_mulVec] at hw
    rw [hc, dotProduct_extendForm_mulVec, transpose_mulVec_frame_mulVec hE, h.orth c _ hw]
    rw [dotProduct_comm (E *ᵥ (Bᵀ *ᵥ c)) w, dotProduct_mulVec w E, ← mulVec_transpose,
      dotProduct_comm (Eᵀ *ᵥ w), sub_self, add_zero]
  · rw [hc] at hne hv ⊢
    rw [dotProduct_extendForm_mulVec, transpose_mulVec_frame_mulVec hE, hdot, sub_self, add_zero]
    exact h.neg c (fun e ↦ hne (by rw [e, mulVec_zero])) (by rwa [hdot] at hv)
  · rw [← mulVec_mulVec] at hw
    rw [dotProduct_extendForm_mulVec]
    obtain ⟨hle, heq⟩ := dotProduct_transpose_mulVec_le hE w
    rcases eq_or_ne (Eᵀ *ᵥ w) 0 with h0 | h0
    · have : 0 < w ⬝ᵥ w := dotProduct_self_pos hne
      simpa [h0] using this
    · linarith [h.pos _ hw h0]

/-- **A slope which vanishes on the complement allows the extension.** -/
theorem IsSlopeForm.extendFrame (h : IsSlopeForm R B H) (hE : Eᵀ * E = 1) :
    IsSlopeForm (R * Eᵀ) (B * Eᵀ) (extendForm E H) := fun u hu hle ↦ by
  rw [dotProduct_extendForm_mulVec] at hle
  obtain ⟨hd, heq⟩ := dotProduct_transpose_mulVec_le hE u
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine h _ (fun e ↦ hu ?_) (by linarith)
  rw [← heq (le_antisymm hd (by simpa [e] using hle))]
  simp [e]

/-- **The cones go to cones.** -/
theorem mem_slopeCone_extendFrame (hv : v ∈ slopeCone R B) (hE : Eᵀ * E = 1) :
    E *ᵥ v ∈ slopeCone (R * Eᵀ) (B * Eᵀ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [rowProjection_mul_transpose hE, ← mulVec_mulVec, ← mulVec_mulVec,
      transpose_mulVec_frame_mulVec hE, hv.1]
  · rw [← mulVec_mulVec, transpose_mulVec_frame_mulVec hE]
    exact hv.2.1
  · rw [dualRow_mul_transpose hE, dotProduct_mulVec, ← mulVec_transpose,
      transpose_mulVec_frame_mulVec hE]
    exact hv.2.2

/-- **The negative projection of the extension** of the rank of the rows is their span, the only
one. -/
theorem isNegativeProjection_extendFrame (h : IsAlignedBirthForm B v H) (hE : Eᵀ * E = 1)
    (hB : IsUnit (B * Bᵀ).det) (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0) :
    IsNegativeProjection (extendForm E H) (i + 1) (E * rowProjection B * Eᵀ) ∧
      IsPositiveOff (extendForm E H) (E * rowProjection B * Eᵀ) ∧
      ∀ Q, IsNegativeProjection (extendForm E H) (i + 1) Q → Q = E * rowProjection B * Eᵀ := by
  have hv0' : E *ᵥ v ≠ 0 := fun e ↦ hv0 (by
    rw [← transpose_mulVec_frame_mulVec hE v, e, mulVec_zero])
  obtain ⟨h₁, h₂⟩ := isNegativeProjection_of_isAlignedBirthForm (h.extendFrame hE)
    (isUnit_det_mul_transpose_frame hE hB) (by
      rw [rowProjection_mul_transpose hE, ← mulVec_mulVec, ← mulVec_mulVec,
        transpose_mulVec_frame_mulVec hE, hv]) hv0'
  rw [rowProjection_mul_transpose hE] at h₁ h₂
  exact ⟨h₁, h₂, fun Q hQ ↦ h₁.eq_of_isPositiveOff hQ h₂⟩

/-- **The axis is the kernel on the side where the cubic term rises.** -/
theorem IsAlignedBirthForm.exists_pos_smul_of_kernel (h : IsAlignedBirthForm B v H)
    (hB : IsUnit (B * Bᵀ).det) (hv : rowProjection B *ᵥ v = v) (hv0 : v ≠ 0)
    {f : (Fin m → ℝ) → ℝ} (hf : ∀ (c : ℝ) u, f (c • u) = c ^ 3 * f u) (hfv : 0 < f v)
    {y : Fin m → ℝ} (hy : H *ᵥ y = 0) (hfy : 0 < f y) : ∃ a : ℝ, 0 < a ∧ y = a • v := by
  obtain ⟨hP, hoff⟩ := isNegativeProjection_of_isAlignedBirthForm h hB hv hv0
  set Q := rowProjection B
  have hw : Q *ᵥ y = y := by
    refine (sub_eq_zero.1 (by_contra fun hne ↦ ?_)).symm
    have h0 : Q *ᵥ (y - Q *ᵥ y) = 0 := by rw [mulVec_sub, mulVec_mulVec, hP.mul_self, sub_self]
    refine (hoff _ h0 hne).ne' ?_
    rw [mulVec_sub, hy, zero_sub, dotProduct_neg, mulVec_mulVec, hP.commute, ← mulVec_mulVec, hy,
      mulVec_zero, dotProduct_zero, neg_zero]
  obtain ⟨a, rfl⟩ := exists_smul_of_mulVec_eq_zero h hv hv0 hw hy
  refine ⟨a, ?_, rfl⟩
  rw [hf] at hfy
  exact (Odd.pow_pos_iff ⟨1, rfl⟩).1 (pos_of_mul_pos_left hfy hfv.le)

end TangleGeneral.Higher
