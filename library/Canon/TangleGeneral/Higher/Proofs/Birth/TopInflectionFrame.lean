import Canon.TangleGeneral.Higher.Proofs.Birth.InflectionFrame
import Canon.TangleGeneral.Higher.Proofs.Birth.TopSlope

/-!
# The fields of a straight frame at a top birth

At the top axis there are as many rows as directions of the plane and one of them has no time.  The
plane map, the product, the coordinates and the axis are those of the rows with times; the rows are
the covectors on the whole plane, times the factors.  Slopes allowed along a frame of the plane
where the row without time vanishes allow the form, with this row reading itself at a large
factor.

## Main definitions

* `TangleGeneral.Higher.topIndex`, `BirthPoint.topFactor`, `topRows`, `topSlope`: **the fields.**

## Main results

* `TangleGeneral.Higher.BirthPoint.IsTopRestriction.isTopAllowed`: **they are aligned.**
* `TangleGeneral.Higher.BirthPoint.IsTopRestriction.exists_topSlope`: **large factors allow them.**
-/

open Matrix Set CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {k j : ℕ}

/-- The row with time of a row at the top, the first for the row without time. -/
def topIndex (b : Fin (j + 1 + 1)) : Fin (j + 1) :=
  Fin.cases 0 id b

/-- The row without time is the only one which is not one with time after the first. -/
theorem topIndex_succ (b : Fin (j + 1)) : topIndex b.succ = b :=
  Fin.cases_succ b

/-- A square matrix with independent rows spans everything. -/
theorem rowProjection_eq_one {m : ℕ} {B : Matrix (Fin m) (Fin m) ℝ} (hB : IsUnit (B * Bᵀ).det) :
    rowProjection B = 1 := by
  have h : IsUnit B.det := isUnit_of_mul_isUnit_left (det_mul B Bᵀ ▸ hB)
  rw [rowProjection, Matrix.mul_inv_rev, ← Matrix.mul_assoc,
    mul_nonsing_inv _ (isUnit_det_transpose _ h), Matrix.one_mul, nonsing_inv_mul _ h]

namespace BirthPoint

variable (D : BirthPoint k (j + 1)) (ax : Fin (k + (j + 1)))

/-- The plane in the coordinates. -/
def topPart : Matrix (Fin (k + (j + 1))) (Fin (k + (j + 1))) ℝ :=
  (orthoBasis (D.product ax le_rfl))ᵀ * D.product ax le_rfl * D.planeMap le_rfl *
    orthoBasis (D.product ax le_rfl)

/-- The factors of the rows. -/
def topFactor (b : Fin (j + 1 + 1)) : ℝ :=
  D.factor le_rfl (topIndex b)

/-- The factors are positive. -/
theorem topFactor_pos (b : Fin (j + 1 + 1)) : 0 < D.topFactor b :=
  D.factor_pos _ _

/-- **The rows**: the covectors on the plane, times the factors. -/
def topRows : Matrix (Fin (j + 1 + 1)) (Fin (k + (j + 1))) ℝ :=
  diagonal D.topFactor * Matrix.of fun a ↦
    D.topPart ax *ᵥ D.covectorRead ax le_rfl (a : Fin (j + 1 + 1))

/-- The rows with times of slopes, with a copy of the first for the row without time. -/
def topReadSlope (S : Matrix (Fin (j + 1)) (Fin (k + (j + 1))) ℝ) :
    Matrix (Fin (j + 1 + 1)) (Fin (k + (j + 1))) ℝ :=
  (diagonal (D.factor le_rfl)⁻¹ * S * D.planeMap le_rfl *
    orthoBasis (D.product ax le_rfl)).submatrix topIndex id

/-- **The slopes**: the rows with times of slopes on the plane over the factors, and the row
without time at a factor. -/
def topSlope (S : Matrix (Fin (j + 1)) (Fin (k + (j + 1))) ℝ) (c : ℝ) :
    Matrix (Fin (j + 1 + 1)) (Fin (k + (j + 1))) ℝ :=
  (D.topReadSlope ax S).updateRow 0 (c • D.topRows ax 0)

/-- **The fields at a top point are aligned.** -/
structure IsTopAllowed : Prop where
  /-- The projection is idempotent. -/
  idem : D.plane * D.plane = D.plane
  /-- Its rank is `j + 2`. -/
  finrank_range : Module.finrank ℝ (LinearMap.range D.plane.mulVecLin) = j + 1 + 1
  /-- The product is an inner product. -/
  posDef : (D.product ax le_rfl).PosDef
  /-- The rows with times are independent on the plane. -/
  isUnit_timed : IsUnit (timedSelection le_rfl * D.plane * (timedSelection le_rfl)ᵀ).det
  /-- The plane holds the rows. -/
  plane_rows : ∀ c, D.plane *ᵥ (orthoBasis (D.product ax le_rfl) *ᵥ ((D.topRows ax)ᵀ *ᵥ c)) =
    orthoBasis (D.product ax le_rfl) *ᵥ ((D.topRows ax)ᵀ *ᵥ c)
  /-- The rows are independent. -/
  isUnit_det : IsUnit (D.topRows ax * (D.topRows ax)ᵀ).det
  /-- The axis is in their span. -/
  axis_span : rowProjection (D.topRows ax) *ᵥ D.axisRead ax le_rfl = D.axisRead ax le_rfl
  /-- It pairs positively with the dual vector of the last row. -/
  axis_dual : 0 < dualRow (D.topRows ax) (Fin.last (j + 1)) ⬝ᵥ D.axisRead ax le_rfl
  /-- The form is aligned. -/
  isAligned : IsAlignedBirthForm (D.topRows ax) (D.axisRead ax le_rfl) (D.formRead ax le_rfl)
  /-- The covectors project to the rows over the factors. -/
  rowProjection_covector : ∀ a : Fin (j + 1 + 1), rowProjection (D.topRows ax) *ᵥ
    D.covectorRead ax le_rfl a = (D.topFactor a)⁻¹ • D.topRows ax a

/-- **Restrictions of a top birth to the plane along a frame.** -/
structure IsTopRestriction (E : Matrix (Fin (k + (j + 1))) (Fin (j + 1 + 1)) ℝ)
    (B : Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℝ) (v : Fin (j + 1 + 1) → ℝ) : Prop
    extends D.IsFrameMatrix ax (le_refl (j + 1)) E where
  /-- The rows are independent. -/
  isUnit_rows : IsUnit (B * Bᵀ).det
  /-- The restricted form is aligned. -/
  aligned : IsAlignedBirthForm B v (Eᵀ * D.form * E)
  /-- The axis pairs positively with the dual vector of the last row. -/
  axis_dual : 0 < dualRow B (Fin.last (j + 1)) ⬝ᵥ v
  /-- The covectors are the rows. -/
  label : ∀ a, (slopeLift ax D.slope * E)ᵀ *ᵥ D.mark.1 a = B a
  /-- The velocity is a positive multiple of the axis. -/
  speed : ∃ a : ℝ, 0 < a ∧ E *ᵥ (a • v) = D.speed

namespace IsTopRestriction

variable {D ax} {E : Matrix (Fin (k + (j + 1))) (Fin (j + 1 + 1)) ℝ}
  {B : Matrix (Fin (j + 1 + 1)) (Fin (j + 1 + 1)) ℝ} {v : Fin (j + 1 + 1) → ℝ}
  (h : D.IsTopRestriction ax E B v)
include h

/-- The coordinates along the columns and back. -/
theorem planeMap_mul_orthoBasis : D.planeMap le_rfl * orthoBasis (D.product ax le_rfl) =
    E * ((orthoBasis (D.product ax le_rfl))ᵀ * D.product ax le_rfl * E)ᵀ := by
  have hG : (D.product ax le_rfl)ᵀ = D.product ax le_rfl := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h.posDef_product.1.eq
  rw [h.planeMap_eq, transpose_mul, transpose_mul, transpose_transpose, hG,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- **The rows** are those along the frame, times the factors. -/
theorem topRows_eq : D.topRows ax = diagonal D.topFactor * B *
    ((orthoBasis (D.product ax le_rfl))ᵀ * D.product ax le_rfl * E)ᵀ := by
  set F := (orthoBasis (D.product ax le_rfl))ᵀ * D.product ax le_rfl * E with hF
  have hN : D.topPart ax = F * Fᵀ := by
    rw [topPart, Matrix.mul_assoc _ (D.planeMap le_rfl), h.planeMap_mul_orthoBasis,
      ← Matrix.mul_assoc, ← hF]
  rw [topRows, Matrix.mul_assoc (diagonal _) B]
  congr 1
  funext a
  show D.topPart ax *ᵥ _ = _
  rw [hN, covectorRead, Matrix.mul_assoc (slopeLift ax D.slope), h.planeMap_mul_orthoBasis,
    ← Matrix.mul_assoc, transpose_mul _ Fᵀ, transpose_transpose, mulVec_mulVec,
    Matrix.mul_assoc F, ← Matrix.mul_assoc Fᵀ, show Fᵀ * F = 1 from h.orthonormal_read,
    Matrix.one_mul, ← mulVec_mulVec _ F, h.label]
  funext c
  simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

/-- **The fields are aligned.** -/
theorem isTopAllowed : D.IsTopAllowed ax := by
  set Q := orthoBasis (D.product ax le_rfl)
  set F := Qᵀ * D.product ax le_rfl * E with hFdef
  have hF : Fᵀ * F = 1 := h.orthonormal_read
  have he := D.topFactor_pos
  have hB := rowProjection_eq_one h.isUnit_rows
  obtain ⟨a, ha, e⟩ := h.speed
  have haxis : D.axisRead ax le_rfl = F *ᵥ (a • v) := by
    rw [axisRead, ← e]
    show (Qᵀ * D.product ax le_rfl) *ᵥ (E *ᵥ (a • v)) = _
    rw [mulVec_mulVec]
  have hQF : Q * F = E := by
    rw [hFdef, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul h.posDef_product), Matrix.one_mul]
  have hal : IsAlignedBirthForm B (a • v) (Eᵀ * D.form * E) :=
    ⟨h.aligned.symm, by rw [mulVec_smul, h.aligned.kernel, smul_zero], h.aligned.orth,
      fun c hc hc' ↦ h.aligned.neg c hc (by simpa [dotProduct_smul, ha.ne'] using hc'),
      h.aligned.pos⟩
  have hrows : D.topRows ax = diagonal D.topFactor * B * Fᵀ := h.topRows_eq
  refine ⟨h.plane_mul_plane, h.finrank_range, h.posDef_product, h.isUnit_det, fun c ↦ ?_, ?_, ?_,
    ?_, ?_, fun b ↦ ?_⟩
  · rw [hrows, transpose_mul, transpose_transpose]
    show D.plane *ᵥ (Q *ᵥ _) = Q *ᵥ _
    rw [← mulVec_mulVec _ F, mulVec_mulVec _ Q F, hQF, mulVec_mulVec _ D.plane E, h.plane_mul]
  · rw [hrows]
    exact isUnit_det_mul_transpose_frame hF (isUnit_det_diagonal_mul he h.isUnit_rows)
  · rw [hrows, haxis, rowProjection_mul_transpose hF, ← mulVec_mulVec, ← mulVec_mulVec,
      transpose_mulVec_frame_mulVec hF, rowProjection_diagonal_mul he, hB, one_mulVec]
  · rw [hrows, haxis, dualRow_mul_transpose hF, dualRow_diagonal_mul he, dotProduct_mulVec,
      ← mulVec_transpose, transpose_mulVec_frame_mulVec hF, smul_dotProduct, dotProduct_smul]
    exact smul_pos (inv_pos.2 (he _)) (smul_pos ha h.axis_dual)
  · rw [hrows, haxis, h.formRead_eq]
    exact (hal.diagonal_mul he).extendFrame hF
  · rw [hrows, rowProjection_mul_transpose hF, rowProjection_diagonal_mul he, hB, Matrix.mul_one,
      covectorRead, Matrix.mul_assoc (slopeLift ax D.slope), h.planeMap_mul_orthoBasis]
    show (F * Fᵀ) *ᵥ ((slopeLift ax D.slope * (E * Fᵀ))ᵀ *ᵥ D.mark.1 b) = _
    rw [← Matrix.mul_assoc (slopeLift ax D.slope), transpose_mul _ Fᵀ, transpose_transpose,
      mulVec_mulVec, Matrix.mul_assoc F, ← Matrix.mul_assoc Fᵀ, hF, Matrix.one_mul,
      ← mulVec_mulVec _ F, h.label]
    funext c
    rw [Matrix.mul_assoc, Pi.smul_apply, diagonal_mul, smul_eq_mul,
      inv_mul_cancel_left₀ (he b).ne']
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]

/-- **Slopes allowed along the frame where the row without time vanishes allow the form at large
factors of it**, and rise along the axis. -/
theorem exists_topSlope {S : Matrix (Fin (j + 1)) (Fin (k + (j + 1))) ℝ}
    (hS : ∀ x, x ≠ 0 → x ⬝ᵥ (Eᵀ * D.form * E) *ᵥ x ≤ 0 → (B *ᵥ x) 0 = 0 →
      0 < ∑ b : Fin (j + 1), ((S * E) *ᵥ x) b * (B *ᵥ x) b.succ)
    (hrise : 0 < ((S * E) *ᵥ v) (Fin.last j)) :
    (∃ c₀ : ℝ, ∀ c, c₀ ≤ c →
      IsSlopeForm (D.topSlope ax S c) (D.topRows ax) (D.formRead ax le_rfl)) ∧
      ∀ c, 0 < (D.topSlope ax S c *ᵥ D.axisRead ax le_rfl) (Fin.last (j + 1)) := by
  set Q := orthoBasis (D.product ax le_rfl)
  set F := Qᵀ * D.product ax le_rfl * E
  have hF : Fᵀ * F = 1 := h.orthonormal_read
  obtain ⟨a, ha, e⟩ := h.speed
  have haxis : D.axisRead ax le_rfl = F *ᵥ (a • v) := by
    rw [axisRead, ← e]
    show (Qᵀ * D.product ax le_rfl) *ᵥ (E *ᵥ (a • v)) = _
    rw [mulVec_mulVec]
  have hread : ∀ u (b : Fin (j + 1 + 1)), (D.topReadSlope ax S *ᵥ u) b =
      (D.topFactor b)⁻¹ * ((S * E) *ᵥ (Fᵀ *ᵥ u)) (topIndex b) := fun u b ↦ by
    show ((diagonal (D.factor le_rfl)⁻¹ * S * D.planeMap le_rfl * Q) *ᵥ u) (topIndex b) = _
    rw [Matrix.mul_assoc _ (D.planeMap le_rfl), h.planeMap_mul_orthoBasis]
    show ((diagonal (D.factor le_rfl)⁻¹ * S * (E * Fᵀ)) *ᵥ u) (topIndex b) = _
    simp only [← mulVec_mulVec, mulVec_diagonal, Pi.inv_apply, topFactor]
  have hrow : ∀ u (b : Fin (j + 1 + 1)), (D.topRows ax *ᵥ u) b =
      D.topFactor b * (B *ᵥ (Fᵀ *ᵥ u)) b := fun u b ↦ by
    rw [h.topRows_eq, Matrix.mul_assoc, ← mulVec_mulVec, mulVec_diagonal, ← mulVec_mulVec]
  refine ⟨exists_forall_isSlopeForm_updateRow fun u hu hle h₀ ↦ ?_, fun c ↦ ?_⟩
  · rw [h.formRead_eq, dotProduct_extendForm_mulVec] at hle
    obtain ⟨hd, heq⟩ := dotProduct_transpose_mulVec_le hF u
    have hx : Fᵀ *ᵥ u ≠ 0 := fun e ↦ hu (by
      have hle' := hle
      rw [e] at hle' hd heq
      simp only [mulVec_zero, dotProduct_zero, sub_zero, zero_add] at hle' hd heq
      exact (heq (le_antisymm hd hle')).symm)
    rw [hrow] at h₀
    have hB₀ : (B *ᵥ (Fᵀ *ᵥ u)) 0 = 0 :=
      (mul_eq_zero.1 h₀).resolve_left (D.topFactor_pos 0).ne'
    refine (hS _ hx (by linarith) hB₀).trans_eq ?_
    conv_rhs => rw [dotProduct, Fin.sum_univ_succ, hrow u 0, hB₀, mul_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hread, hrow, topIndex_succ, mul_mul_mul_comm, inv_mul_cancel₀ (D.topFactor_pos _).ne',
      one_mul]
  · have hl : Fin.last (j + 1) = (Fin.last j).succ := rfl
    rw [topSlope, mulVec, updateRow_ne (hl ▸ Fin.succ_ne_zero _), hl]
    show 0 < (D.topReadSlope ax S *ᵥ _) (Fin.last j).succ
    rw [hread, haxis, transpose_mulVec_frame_mulVec hF, topIndex_succ, mulVec_smul, Pi.smul_apply,
      smul_eq_mul]
    exact mul_pos (inv_pos.2 (D.topFactor_pos _)) (mul_pos ha hrise)

end IsTopRestriction

end BirthPoint

end TangleGeneral.Higher
