import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Hessians of an aligned Morse class

At a critical point of an aligned class the negative directions are spanned by the rows of a
matrix `B`, their orthogonal complement is positive and so is the kernel of the rows `R` of the
horizontal coordinates.  For fixed `B` and `R` these forms are convex, they need `R` to be
invertible on the negative directions, and they are negative across the kernel of the rows.

## Main definitions

* `TangleGeneral.Higher.rowProjection B`: the projection to the span of the rows.
* `TangleGeneral.Higher.IsAlignedForm R B H`: the forms of the class.

## Main results

* `TangleGeneral.Higher.convex_setOf_isAlignedForm`, `IsAlignedForm.isUnit_det`
* `TangleGeneral.Higher.IsAlignedForm.neg_of_orth`: negative across the kernel of the rows.
-/

open Matrix Set

noncomputable section

namespace TangleGeneral.Higher

variable {d j : ℕ}

/-- The orthogonal projection to the span of independent rows. -/
def rowProjection (B : Matrix (Fin j) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Bᵀ * (B * Bᵀ)⁻¹ * B

/-- The forms of an aligned class: negative on the span of the rows of `B`, positive on its
orthogonal complement, which they separate, and on the kernel of `R`. -/
structure IsAlignedForm (R B : Matrix (Fin j) (Fin d) ℝ) (H : Matrix (Fin d) (Fin d) ℝ) :
    Prop where
  /-- The form is symmetric. -/
  symm : Hᵀ = H
  /-- It separates the span from its complement. -/
  orth : ∀ c w, B *ᵥ w = 0 → (Bᵀ *ᵥ c) ⬝ᵥ H *ᵥ w = 0
  /-- It is negative on the span. -/
  neg : ∀ c, Bᵀ *ᵥ c ≠ 0 → (Bᵀ *ᵥ c) ⬝ᵥ H *ᵥ (Bᵀ *ᵥ c) < 0
  /-- It is positive on the complement. -/
  pos : ∀ w, B *ᵥ w = 0 → w ≠ 0 → 0 < w ⬝ᵥ H *ᵥ w
  /-- It is positive on the kernel of the rows of the coordinates. -/
  pos_rows : ∀ u, R *ᵥ u = 0 → u ≠ 0 → 0 < u ⬝ᵥ H *ᵥ u

/-- **The forms of an aligned class are convex.** -/
theorem convex_setOf_isAlignedForm (R B : Matrix (Fin j) (Fin d) ℝ) :
    Convex ℝ {H | IsAlignedForm R B H} := by
  intro H hH K hK a b ha hb hab
  have hv : ∀ u w, u ⬝ᵥ (a • H + b • K) *ᵥ w = a * (u ⬝ᵥ H *ᵥ w) + b * (u ⬝ᵥ K *ᵥ w) := fun u w ↦ by
    simp [add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul]
  have comb : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun {x y} hx hy ↦
    (convex_Ioi (0 : ℝ)) hx hy ha hb hab
  refine ⟨by simp [hH.symm, hK.symm], fun c w hw ↦ by simp [hv, hH.orth c w hw, hK.orth c w hw],
    fun c hc ↦ ?_, fun w hw hw' ↦ ?_, fun u hu hu' ↦ ?_⟩
  · rw [hv]
    have := comb (neg_pos.2 (hH.neg c hc)) (neg_pos.2 (hK.neg c hc))
    linarith
  · rw [hv]
    exact comb (hH.pos w hw hw') (hK.pos w hw hw')
  · rw [hv]
    exact comb (hH.pos_rows u hu hu') (hK.pos_rows u hu hu')

variable {R B : Matrix (Fin j) (Fin d) ℝ}

/-- Where `R` is invertible on the span of the rows the rows are independent. -/
theorem isUnit_det_mul_transpose (h : IsUnit (R * Bᵀ).det) : IsUnit (B * Bᵀ).det := by
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
  have hz : (B * Bᵀ) *ᵥ (c - c') = 0 := by rw [mulVec_sub, he, sub_self]
  have hb : Bᵀ *ᵥ (c - c') = 0 := dotProduct_self_eq_zero.1 (by
    rw [← mulVec_mulVec] at hz
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, transpose_transpose, hz]
    simp)
  exact sub_eq_zero.1 (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h)
    (by rw [← mulVec_mulVec, hb]; simp))

/-- The rows of the projection are those of the matrix. -/
theorem mul_rowProjection (h : IsUnit (B * Bᵀ).det) : B * rowProjection B = B := by
  rw [rowProjection, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.one_mul]

/-- The projection is symmetric. -/
theorem transpose_rowProjection : (rowProjection B)ᵀ = rowProjection B := by
  simp [rowProjection, transpose_mul, transpose_nonsing_inv, Matrix.mul_assoc]

/-- The projection is idempotent. -/
theorem rowProjection_mul_self (h : IsUnit (B * Bᵀ).det) :
    rowProjection B * rowProjection B = rowProjection B := by
  conv_lhs => arg 1; rw [rowProjection]
  rw [Matrix.mul_assoc (Bᵀ * (B * Bᵀ)⁻¹), mul_rowProjection h]
  rfl

/-- A nonzero vector has a positive square. -/
theorem dotProduct_self_pos {v : Fin d → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (v a)).lt_of_ne
    (Ne.symm (mt dotProduct_self_eq_zero.1 hv))

/-- The square of an image is at most that of the matrix times that of the vector. -/
theorem dotProduct_mulVec_self_le (C : Matrix (Fin j) (Fin d) ℝ) (v : Fin d → ℝ) :
    C *ᵥ v ⬝ᵥ C *ᵥ v ≤ (∑ a, ∑ b, C a b ^ 2) * (v ⬝ᵥ v) := by
  simp only [dotProduct, mulVec, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (C a) v
  simpa [sq, Finset.sum_mul] using this

namespace IsAlignedForm

variable {H : Matrix (Fin d) (Fin d) ℝ} (hH : IsAlignedForm R B H)
include hH

/-- **Such forms need `R` to be invertible on the span** of independent rows. -/
theorem isUnit_det (hB : IsUnit (B * Bᵀ).det) : IsUnit (R * Bᵀ).det := by
  refine isUnit_iff_isUnit_det _ |>.1 (mulVec_injective_iff_isUnit.1 fun c c' he ↦ ?_)
  have hr : R *ᵥ (Bᵀ *ᵥ (c - c')) = 0 := by rw [mulVec_mulVec, mulVec_sub, he, sub_self]
  have hb : Bᵀ *ᵥ (c - c') = 0 := by
    by_contra hne
    exact (hH.neg _ hne).not_gt (hH.pos_rows _ hr hne)
  exact sub_eq_zero.1 (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hB)
    (by rw [← mulVec_mulVec, hb]; simp))

/-- **A nonzero vector orthogonal to the kernel of the rows has a negative value.** -/
theorem neg_of_orth (h : IsUnit (R * Bᵀ).det) {v : Fin d → ℝ} (hv : v ≠ 0)
    (horth : ∀ z, R *ᵥ z = 0 → z ⬝ᵥ H *ᵥ v = 0) : v ⬝ᵥ H *ᵥ v < 0 := by
  by_contra hnonneg
  set c := (R * Bᵀ)⁻¹ *ᵥ (R *ᵥ v) with hc
  set z := v - Bᵀ *ᵥ c with hzdef
  have hz : R *ᵥ z = 0 := by
    rw [hzdef, mulVec_sub, mulVec_mulVec, hc, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv _ h, Matrix.one_mul, sub_self]
  have hcomm : ∀ x y, x ⬝ᵥ H *ᵥ y = y ⬝ᵥ H *ᵥ x := fun x y ↦ by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, hH.symm, dotProduct_comm]
  have hu : Bᵀ *ᵥ c = v - z := (sub_sub_cancel _ _).symm
  have hzz : 0 ≤ z ⬝ᵥ H *ᵥ z := by
    rcases eq_or_ne z 0 with h0 | h0
    · simp [h0]
    · exact (hH.pos_rows z hz h0).le
  have hu0 : Bᵀ *ᵥ c = 0 := by
    by_contra hne
    have := hH.neg c hne
    rw [hu] at this
    simp only [sub_dotProduct, dotProduct_sub, mulVec_sub, hcomm v z, horth z hz] at this
    linarith
  have hzv : z = v := by rw [hzdef, hu0, sub_zero]
  exact (hH.pos_rows v (hzv ▸ hz) hv).ne' (horth v (hzv ▸ hz))

end IsAlignedForm

end TangleGeneral.Higher
