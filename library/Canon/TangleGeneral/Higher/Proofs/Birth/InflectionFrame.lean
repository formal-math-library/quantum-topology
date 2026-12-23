import Canon.TangleGeneral.Higher.Proofs.Birth.FrameExtension
import Canon.TangleGeneral.Higher.Proofs.Birth.OrthoCoordinates
import Canon.TangleGeneral.Higher.Proofs.Birth.RowScale

/-!
# The fields of a straight frame at a birth

From the plane and the form of a member at the inflection of its axis, the slope and the velocity
there and the mark, the fields of a straight frame are formulas.  The plane is completed by the
vectors on which the rows read by the times vanish, the product is that of the mark on the lifted
plane and the standard one on these vectors, the coordinates are orthonormal for it, and the rows
are the covectors on the negative directions, times the factors of the weights.  Along any
orthonormal frame of the plane the form and the covectors restrict to those of the member.

## Main definitions

* `TangleGeneral.Higher.BirthPoint`: the data at a point.
* `TangleGeneral.Higher.BirthPoint.planeMap`, `product`, `formRead`, `rowsRead`, `axisRead`: **the
  fields.**

## Main results

* `TangleGeneral.Higher.BirthPoint.IsFrameMatrix.formRead_eq`: the form is the extended one.
* `TangleGeneral.Higher.BirthPoint.IsBirthRestriction.isAllowed`: **the fields are allowed aligned
  ones**; `slope_read`: so are further slopes allowed along the frame.
-/

open Matrix Set CobordismGeneral

noncomputable section

namespace TangleGeneral.Higher

variable {k n i : ℕ}

/-- The horizontal coordinates read by the times of the rows, as rows. -/
def timedSelection (hi : i + 1 ≤ n) : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  (1 : Matrix (Fin (k + n)) (Fin (k + n)) ℝ).submatrix
    (fun b ↦ ⟨k + n - (i + 1) + b, by omega⟩) id

/-- Their values. -/
theorem timedSelection_mulVec (hi : i + 1 ≤ n) (x : Fin (k + n) → ℝ) (b : Fin (i + 1)) :
    (timedSelection (k := k) hi *ᵥ x) b = x ⟨k + n - (i + 1) + b, by omega⟩ := by
  simp [timedSelection, mulVec, dotProduct, Matrix.one_apply, Finset.sum_ite_eq]

/-- The projection onto a plane along the vectors of the kernel of rows which are orthogonal to
those of the plane there. -/
def obliquePlane {d j : ℕ} (R : Matrix (Fin j) (Fin d) ℝ) (P : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  P + P * Rᵀ * (R * P * Rᵀ)⁻¹ * R * (1 - P)

/-- The horizontal vectors with the last coordinate of a slope along the axis. -/
def slopeLift (ax : Fin (k + n)) (a₀ : ℝ) : Matrix (Fin (k + (n + 1))) (Fin (k + n)) ℝ :=
  fun r c ↦ Fin.snoc (α := fun _ : Fin (k + n + 1) ↦ ℝ) (fun r' ↦ if r' = c then 1 else 0)
    (if c = ax then a₀ else 0) r

/-- **The data at a point of a birth**: the plane and the form on horizontal coordinates, the
slope and the velocity along the axis, and the mark. -/
structure BirthPoint (k n : ℕ) where
  /-- The orthogonal projection to the plane. -/
  plane : Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The form. -/
  form : Matrix (Fin (k + n)) (Fin (k + n)) ℝ
  /-- The slope. -/
  slope : ℝ
  /-- The velocity along the axis. -/
  speed : Fin (k + n) → ℝ
  /-- The mark. -/
  mark : Mark k n

namespace BirthPoint

variable (D : BirthPoint k n) (ax : Fin (k + n)) (hi : i + 1 ≤ n)

/-- **The plane.** -/
def planeMap : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  obliquePlane (timedSelection hi) D.plane

/-- **The product**: that of the mark on the lifted plane. -/
def product : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  (slopeLift ax D.slope * D.planeMap hi)ᵀ * D.mark.2.1.1 * (slopeLift ax D.slope * D.planeMap hi) +
    (1 - D.planeMap hi)ᵀ * (1 - D.planeMap hi)

/-- **The form** in the coordinates orthonormal for the product. -/
def formRead : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  (orthoBasis (D.product ax hi))ᵀ * ((D.planeMap hi)ᵀ * D.form * D.planeMap hi +
    (1 - D.planeMap hi)ᵀ * (1 - D.planeMap hi)) * orthoBasis (D.product ax hi)

/-- The covectors in these coordinates. -/
def covectorRead (a : Fin (n + 1)) : Fin (k + n) → ℝ :=
  (slopeLift ax D.slope * D.planeMap hi * orthoBasis (D.product ax hi))ᵀ *ᵥ D.mark.1 a

open Classical in
/-- The negative projection. -/
def negativePart : Matrix (Fin (k + n)) (Fin (k + n)) ℝ :=
  Classical.epsilon (IsNegativeProjection (D.formRead ax hi) (i + 1))

/-- The factors of the weights. -/
def factor (b : Fin (i + 1)) : ℝ :=
  Real.exp (D.mark.2.2 (⟨k + n - (i + 1) + b, by omega⟩ : Fin (k + n)).castSucc / 2)

/-- The rows before the factors. -/
def baseRows : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  Matrix.of fun a ↦ D.negativePart ax hi *ᵥ D.covectorRead ax hi (a.castLE (by omega))

/-- **The rows.** -/
def rowsRead : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  diagonal (D.factor hi) * D.baseRows ax hi

/-- **The axis.** -/
def axisRead : Fin (k + n) → ℝ :=
  orthoRead (D.product ax hi) D.speed

/-- **The slope.** -/
def slopeRead : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ :=
  timedSelection hi * orthoBasis (D.product ax hi)

/-- The factors are positive. -/
theorem factor_pos (b : Fin (i + 1)) : 0 < D.factor hi b :=
  Real.exp_pos _

/-- **The fields at a point are allowed aligned ones**: the product is an inner product, the plane
of rank `n + 1` holds the rows, and these with the axis and the form are allowed by the slope. -/
structure IsAllowed : Prop where
  /-- The projection is idempotent. -/
  idem : D.plane * D.plane = D.plane
  /-- Its rank is `n + 1`. -/
  finrank_range : Module.finrank ℝ (LinearMap.range D.plane.mulVecLin) = n + 1
  /-- The product is an inner product. -/
  posDef : (D.product ax hi).PosDef
  /-- The rows read by the times are independent on the plane. -/
  isUnit_timed : IsUnit (timedSelection hi * D.plane * (timedSelection hi)ᵀ).det
  /-- The plane holds the rows. -/
  plane_rows : ∀ c, D.plane *ᵥ (orthoBasis (D.product ax hi) *ᵥ ((D.rowsRead ax hi)ᵀ *ᵥ c)) =
    orthoBasis (D.product ax hi) *ᵥ ((D.rowsRead ax hi)ᵀ *ᵥ c)
  /-- The rows are independent. -/
  isUnit_det : IsUnit (D.rowsRead ax hi * (D.rowsRead ax hi)ᵀ).det
  /-- The axis is in their span. -/
  axis_span : rowProjection (D.rowsRead ax hi) *ᵥ D.axisRead ax hi = D.axisRead ax hi
  /-- It pairs positively with the dual vector of the last row. -/
  axis_dual : 0 < dualRow (D.rowsRead ax hi) (Fin.last i) ⬝ᵥ D.axisRead ax hi
  /-- It rises along the slope. -/
  axis_rise : 0 < (D.slopeRead ax hi *ᵥ D.axisRead ax hi) (Fin.last i)
  /-- The form is aligned. -/
  isAligned : IsAlignedBirthForm (D.rowsRead ax hi) (D.axisRead ax hi) (D.formRead ax hi)
  /-- The slope allows it. -/
  isSlopeForm : IsSlopeForm (D.slopeRead ax hi) (D.rowsRead ax hi) (D.formRead ax hi)
  /-- The covectors project to the rows over the factors. -/
  rowProjection_covector : ∀ a : Fin (i + 1), rowProjection (D.rowsRead ax hi) *ᵥ
    D.covectorRead ax hi (a.castLE (by omega)) = (D.factor hi a)⁻¹ • D.rowsRead ax hi a
  /-- The negative part is the negative projection. -/
  isNegative : IsNegativeProjection (D.formRead ax hi) (i + 1) (D.negativePart ax hi)
  /-- The form is positive off it. -/
  isPositiveOff : IsPositiveOff (D.formRead ax hi) (D.negativePart ax hi)

variable {D hi} in
/-- The rows do not see what the plane map kills, where they are independent on the plane. -/
theorem timedSelection_mul_planeMap
    (hdet : IsUnit (timedSelection hi * D.plane * (timedSelection hi)ᵀ).det) :
    timedSelection hi * D.planeMap hi = timedSelection hi := by
  rw [planeMap, obliquePlane, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.one_mul,
    Matrix.mul_sub, Matrix.mul_one, add_sub_cancel]

/-- A matrix whose columns span the plane, orthonormal for the product of the mark, and on which
the rows read by the times are onto. -/
structure IsFrameMatrix (E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ) : Prop where
  /-- The columns are in the plane. -/
  plane_mul : D.plane * E = E
  /-- They span it. -/
  exists_eq : ∀ y, ∃ x, D.plane *ᵥ y = E *ᵥ x
  /-- The projection is orthogonal. -/
  transpose_plane : D.planeᵀ = D.plane
  /-- The rows are onto there. -/
  surjective : Function.Surjective (timedSelection hi * E).mulVec
  /-- The lifted columns are orthonormal. -/
  orthonormal : (slopeLift ax D.slope * E)ᵀ * D.mark.2.1.1 * (slopeLift ax D.slope * E) = 1

namespace IsFrameMatrix

variable {D ax hi} {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ} (h : D.IsFrameMatrix ax hi E)
include h

/-- The projection is idempotent. -/
theorem plane_mul_plane : D.plane * D.plane = D.plane := Matrix.ext_iff_mulVec.2 fun y ↦ by
  obtain ⟨x, hx⟩ := h.exists_eq y
  rw [← mulVec_mulVec, hx, mulVec_mulVec, h.plane_mul]

/-- The columns are independent. -/
theorem injective_mulVec : Function.Injective E.mulVec := fun x y e ↦ by
  have h1 := congrArg (fun z ↦ (slopeLift ax D.slope * E)ᵀ *ᵥ
    (D.mark.2.1.1 *ᵥ (slopeLift ax D.slope *ᵥ z))) e
  have h2 : ∀ z, (slopeLift ax D.slope * E)ᵀ *ᵥ
      (D.mark.2.1.1 *ᵥ (slopeLift ax D.slope *ᵥ (E *ᵥ z))) = z := fun z ↦ by
    rw [mulVec_mulVec _ (slopeLift ax D.slope) E, mulVec_mulVec, mulVec_mulVec, h.orthonormal,
      one_mulVec]
  simpa only [h2] using h1

/-- The plane has rank `n + 1`. -/
theorem finrank_range : Module.finrank ℝ (LinearMap.range D.plane.mulVecLin) = n + 1 := by
  have e : LinearMap.range D.plane.mulVecLin = LinearMap.range E.mulVecLin := by
    ext y
    refine ⟨?_, fun ⟨x, hx⟩ ↦ ⟨y, ?_⟩⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := h.exists_eq z
      exact ⟨x, hx.symm⟩
    · rw [← hx, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, h.plane_mul]
  rw [e, LinearMap.finrank_range_of_inj (f := E.mulVecLin) h.injective_mulVec,
    Module.finrank_fin_fun]

/-- The rows are independent on the plane. -/
theorem isUnit_det : IsUnit (timedSelection hi * D.plane * (timedSelection hi)ᵀ).det := by
  set R : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ := timedSelection hi
  refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun c c' hc ↦ sub_eq_zero.1 ?_)
  set e := c - c'
  have he : (R * D.plane * Rᵀ) *ᵥ e = 0 := by
    rw [mulVec_sub]
    exact sub_eq_zero.2 hc
  have h0 : D.plane *ᵥ (Rᵀ *ᵥ e) = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    rw [dotProduct_mulVec (D.plane *ᵥ _) D.plane, ← mulVec_transpose, h.transpose_plane,
      mulVec_mulVec _ D.plane D.plane, h.plane_mul_plane, dotProduct_mulVec (D.plane *ᵥ _) Rᵀ,
      vecMul_transpose, mulVec_mulVec, mulVec_mulVec, he, zero_dotProduct]
  obtain ⟨x, hx⟩ := h.surjective e
  refine dotProduct_self_eq_zero.1 ?_
  conv_lhs => arg 2; rw [← hx, ← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, ← h.plane_mul, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, h.transpose_plane, h0, zero_dotProduct]

/-- The plane map fixes the columns. -/
theorem planeMap_mul : D.planeMap hi * E = E := by
  rw [planeMap, obliquePlane, Matrix.add_mul, h.plane_mul, Matrix.mul_assoc _ (1 - D.plane),
    Matrix.sub_mul, Matrix.one_mul, h.plane_mul, sub_self, Matrix.mul_zero, add_zero]

/-- It takes values in the plane. -/
theorem exists_planeMap_eq (y : Fin (k + n) → ℝ) : ∃ x, D.planeMap hi *ᵥ y = E *ᵥ x := by
  obtain ⟨x, hx⟩ := h.exists_eq (y + ((timedSelection (k := k) hi)ᵀ *
    (timedSelection hi * D.plane * (timedSelection hi)ᵀ)⁻¹ * timedSelection hi *
      (1 - D.plane)) *ᵥ y)
  exact ⟨x, by rw [← hx, mulVec_add, planeMap, obliquePlane, add_mulVec, mulVec_mulVec];
               simp only [Matrix.mul_assoc]⟩

/-- It is idempotent. -/
theorem planeMap_mul_planeMap : D.planeMap hi * D.planeMap hi = D.planeMap hi :=
  Matrix.ext_iff_mulVec.2 fun y ↦ by
    obtain ⟨x, hx⟩ := h.exists_planeMap_eq y
    rw [← mulVec_mulVec, hx, mulVec_mulVec, h.planeMap_mul]

/-- The product on the plane is that of the mark. -/
theorem product_mul : D.product ax hi * E =
    (slopeLift ax D.slope * D.planeMap hi)ᵀ * D.mark.2.1.1 * (slopeLift ax D.slope * E) := by
  rw [product, Matrix.add_mul, Matrix.mul_assoc _ _ E, Matrix.mul_assoc (slopeLift ax D.slope),
    h.planeMap_mul, Matrix.mul_assoc _ (1 - D.planeMap hi) E, Matrix.sub_mul, Matrix.one_mul,
    h.planeMap_mul, sub_self, Matrix.mul_zero, add_zero]

/-- The columns are orthonormal for the product. -/
theorem transpose_mul_product_mul : Eᵀ * D.product ax hi * E = 1 := by
  rw [Matrix.mul_assoc, h.product_mul]
  refine Eq.trans ?_ h.orthonormal
  simp only [transpose_mul, Matrix.mul_assoc]
  conv_rhs => arg 1; rw [← h.planeMap_mul]
  simp only [transpose_mul, Matrix.mul_assoc]

/-- The product is an inner product. -/
theorem posDef_product : (D.product ax hi).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨?_, fun u hu ↦ ?_⟩
  · have hG : D.mark.2.1.1ᵀ = D.mark.2.1.1 := by
      simpa [conjTranspose_eq_transpose_of_trivial] using D.mark.2.1.2.1.eq
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    simp [product, transpose_mul, hG, Matrix.mul_assoc]
  obtain ⟨x, hx⟩ := h.exists_planeMap_eq u
  set w := u - D.planeMap hi *ᵥ u with hw
  have e : u ⬝ᵥ D.product ax hi *ᵥ u =
      (slopeLift ax D.slope *ᵥ (E *ᵥ x)) ⬝ᵥ D.mark.2.1.1 *ᵥ (slopeLift ax D.slope *ᵥ (E *ᵥ x)) +
        w ⬝ᵥ w := by
    simp only [product, add_mulVec, dotProduct_add, ← mulVec_mulVec, dotProduct_mulVec u,
      vecMul_transpose, sub_mulVec, one_mulVec, ← hx, hw]
  simp only [star_trivial, e]
  have hx0 : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (w a)
  rcases eq_or_ne (slopeLift ax D.slope *ᵥ (E *ᵥ x)) 0 with h0 | h0
  · have hE0 : E *ᵥ x = 0 := by
      have h1 := congrArg (fun N ↦ N *ᵥ x) h.orthonormal
      simp only [← mulVec_mulVec, h0, mulVec_zero, one_mulVec] at h1
      rw [← h1, mulVec_zero]
    have hwu : w = u := by rw [hw, hx, hE0, sub_zero]
    simpa [h0, hwu] using dotProduct_self_pos hu
  · have := D.mark.2.1.2.dotProduct_mulVec_pos h0
    simp only [star_trivial] at this
    linarith

/-- The coordinate frame of the columns. -/
theorem orthonormal_read :
    ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E)ᵀ *
      ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E) = 1 := by
  set G := D.product ax hi
  set Q := orthoBasis G
  have hG : Gᵀ = G := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h.posDef_product.1.eq
  have hQ : Q * (Qᵀ * G) = 1 := mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul h.posDef_product)
  calc (Qᵀ * G * E)ᵀ * (Qᵀ * G * E) = Eᵀ * G * (Q * (Qᵀ * G)) * E := by
        simp only [transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
    _ = 1 := by rw [hQ, Matrix.mul_one, h.transpose_mul_product_mul]

/-- The product on what the plane map kills is the standard one. -/
theorem product_mul_sub : D.product ax hi * (1 - D.planeMap hi) =
    (1 - D.planeMap hi)ᵀ * (1 - D.planeMap hi) := by
  set P := D.planeMap hi with hPdef
  have h2 : P * (1 - P) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, h.planeMap_mul_planeMap, sub_self]
  have h1 : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, h2, sub_zero]
  rw [product, ← hPdef, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc (slopeLift ax D.slope),
    h2, Matrix.mul_zero, Matrix.mul_zero, zero_add, Matrix.mul_assoc, h1]

/-- **The plane map is the orthogonal projection** for the product. -/
theorem planeMap_eq : D.planeMap hi = E * (Eᵀ * D.product ax hi) := by
  set P := D.planeMap hi
  set G := D.product ax hi
  have hz : Eᵀ * G * (1 - P) = 0 := by
    rw [Matrix.mul_assoc, h.product_mul_sub, ← Matrix.mul_assoc, ← transpose_mul, Matrix.sub_mul,
      Matrix.one_mul, h.planeMap_mul,
      sub_self, transpose_zero, Matrix.zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hz
  rw [hz]
  refine Matrix.ext_iff_mulVec.2 fun y ↦ ?_
  obtain ⟨x, hx⟩ := h.exists_planeMap_eq y
  rw [← mulVec_mulVec _ E, ← mulVec_mulVec, hx, mulVec_mulVec _ (Eᵀ * G),
    h.transpose_mul_product_mul, one_mulVec]

/-- **The form is the extension** of its restriction. -/
theorem formRead_eq : D.formRead ax hi =
    extendForm ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E) (Eᵀ * D.form * E) := by
  set P := D.planeMap hi with hPdef
  set G := D.product ax hi
  set Q := orthoBasis G
  have hG : Gᵀ = G := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h.posDef_product.1.eq
  have hres : (1 - P)ᵀ * (1 - P) = G * (1 - P) := h.product_mul_sub.symm
  have hQGQ : Qᵀ * G * Q = 1 := transpose_orthoBasis_mul_mul h.posDef_product
  rw [formRead, ← hPdef, hres]
  conv_lhs => rw [show P = E * (Eᵀ * G) from h.planeMap_eq]
  rw [extendForm]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    transpose_mul, transpose_transpose, hG, Matrix.mul_assoc]
  rw [show Qᵀ * (G * Q) = 1 by rw [← Matrix.mul_assoc]; exact hQGQ]

end IsFrameMatrix

/-- **Restrictions of a birth to the plane along a frame**: aligned with the covectors projecting to
the rows, allowed by the weighted slope, and with the velocity on the rising side of the axis. -/
structure IsBirthRestriction (E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ)
    (B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ) : Prop
    extends D.IsFrameMatrix ax hi E where
  /-- The rows are independent. -/
  isUnit_rows : IsUnit (B * Bᵀ).det
  /-- The restricted form is aligned. -/
  aligned : IsAlignedBirthForm B v (Eᵀ * D.form * E)
  /-- The axis is in the span. -/
  axis_span : rowProjection B *ᵥ v = v
  /-- It pairs positively with the dual vector of the last row. -/
  axis_dual : 0 < dualRow B (Fin.last i) ⬝ᵥ v
  /-- The covectors project to the rows. -/
  label : ∀ a : Fin (i + 1),
    rowProjection B *ᵥ ((slopeLift ax D.slope * E)ᵀ *ᵥ D.mark.1 (a.castLE (by omega))) = B a
  /-- The weighted slope allows the form. -/
  slope : IsSlopeForm (diagonal (D.factor hi) * (timedSelection hi * E)) B (Eᵀ * D.form * E)
  /-- It rises along the axis. -/
  rise : 0 < ((diagonal (D.factor hi) * (timedSelection hi * E)) *ᵥ v) (Fin.last i)
  /-- The velocity is a positive multiple of the axis. -/
  speed : ∃ a : ℝ, 0 < a ∧ E *ᵥ (a • v) = D.speed

namespace IsBirthRestriction

variable {D ax hi} {E : Matrix (Fin (k + n)) (Fin (n + 1)) ℝ}
  {B : Matrix (Fin (i + 1)) (Fin (n + 1)) ℝ} {v : Fin (n + 1) → ℝ}
  (h : D.IsBirthRestriction ax hi E B v)
include h

/-- The coordinates along the columns and back. -/
theorem planeMap_mul_orthoBasis : D.planeMap hi * orthoBasis (D.product ax hi) =
    E * ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E)ᵀ := by
  have hG : (D.product ax hi)ᵀ = D.product ax hi := by
    simpa [conjTranspose_eq_transpose_of_trivial] using h.posDef_product.1.eq
  rw [h.planeMap_eq, transpose_mul, transpose_mul, transpose_transpose, hG,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- **The rows** are those along the frame, times the factors. -/
theorem rowsRead_eq : D.negativePart ax hi =
      (orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E * rowProjection B *
        ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E)ᵀ ∧
    D.rowsRead ax hi = diagonal (D.factor hi) * B *
      ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E)ᵀ ∧
    IsNegativeProjection (D.formRead ax hi) (i + 1) (D.negativePart ax hi) ∧
    IsPositiveOff (D.formRead ax hi) (D.negativePart ax hi) := by
  set F := (orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E
  have hF : Fᵀ * F = 1 := h.orthonormal_read
  have hv0 : v ≠ 0 := fun e ↦ by simpa [e] using h.axis_dual
  obtain ⟨hP₁, hP₂, hP₃⟩ :=
    isNegativeProjection_extendFrame h.aligned hF h.isUnit_rows h.axis_span hv0
  rw [← h.formRead_eq] at hP₁ hP₂ hP₃
  have hN : D.negativePart ax hi = F * rowProjection B * Fᵀ :=
    hP₃ _ (Classical.epsilon_spec ⟨_, hP₁⟩)
  have hBase : D.baseRows ax hi = B * Fᵀ := funext fun a ↦ by
    show D.negativePart ax hi *ᵥ _ = _
    rw [hN, covectorRead, Matrix.mul_assoc (slopeLift ax D.slope), h.planeMap_mul_orthoBasis,
      ← Matrix.mul_assoc, transpose_mul _ Fᵀ, transpose_transpose, ← mulVec_mulVec _ F,
      ← mulVec_mulVec, ← mulVec_mulVec, transpose_mulVec_frame_mulVec hF, h.label]
    funext c
    simp [Matrix.mul_apply, mulVec, dotProduct, mul_comm]
  exact ⟨hN, by rw [rowsRead, hBase, Matrix.mul_assoc], hN ▸ hP₁, hN ▸ hP₂⟩

/-- **The axis** is that along the frame, positively scaled. -/
theorem exists_axisRead_eq : ∃ a : ℝ, 0 < a ∧ D.axisRead ax hi =
    ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E) *ᵥ (a • v) := by
  obtain ⟨a, ha, e⟩ := h.speed
  refine ⟨a, ha, ?_⟩
  rw [axisRead, ← e]
  show ((orthoBasis (D.product ax hi))ᵀ * D.product ax hi) *ᵥ (E *ᵥ (a • v)) = _
  rw [mulVec_mulVec]

/-- **Slopes allowed along the frame are allowed in the coordinates**, with the inverse factors
and zero off the plane, and rise along the axis there. -/
theorem slope_read {S : Matrix (Fin (i + 1)) (Fin (k + n)) ℝ}
    (hS : IsSlopeForm (S * E) B (Eᵀ * D.form * E)) (hrise : 0 < ((S * E) *ᵥ v) (Fin.last i)) :
    IsSlopeForm
        ((diagonal (D.factor hi)⁻¹ : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ) * S * D.planeMap hi *
          orthoBasis (D.product ax hi)) (D.rowsRead ax hi) (D.formRead ax hi) ∧
      0 < ((((diagonal (D.factor hi)⁻¹ : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ) * S *
          D.planeMap hi * orthoBasis (D.product ax hi))) *ᵥ D.axisRead ax hi) (Fin.last i) := by
  set F := (orthoBasis (D.product ax hi))ᵀ * D.product ax hi * E
  have hF : Fᵀ * F = 1 := h.orthonormal_read
  have he := D.factor_pos hi
  obtain ⟨a, ha, haxis⟩ := h.exists_axisRead_eq
  have e : (diagonal (D.factor hi)⁻¹ : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ) * S * D.planeMap hi *
      orthoBasis (D.product ax hi) = diagonal (D.factor hi)⁻¹ * (S * E) * Fᵀ := by
    rw [Matrix.mul_assoc _ (D.planeMap hi), h.planeMap_mul_orthoBasis]
    show diagonal (D.factor hi)⁻¹ * S * (E * Fᵀ) = _
    simp only [Matrix.mul_assoc]
  rw [e, h.rowsRead_eq.2.1, haxis, h.formRead_eq]
  refine ⟨(isSlopeForm_diagonal_mul hS he).extendFrame hF, ?_⟩
  rw [← mulVec_mulVec, transpose_mulVec_frame_mulVec hF, mulVec_smul, ← mulVec_mulVec,
    Pi.smul_apply, smul_eq_mul, mulVec_diagonal, Pi.inv_apply]
  exact mul_pos ha (mul_pos (inv_pos.2 (he _)) hrise)

/-- **The fields are allowed and aligned.** -/
theorem isAllowed : D.IsAllowed ax hi := by
  set Q := orthoBasis (D.product ax hi)
  set F := Qᵀ * D.product ax hi * E with hFdef
  have hF : Fᵀ * F = 1 := h.orthonormal_read
  have he := D.factor_pos hi
  obtain ⟨hN, hrows, hneg, hoff⟩ := h.rowsRead_eq
  obtain ⟨a, ha, haxis⟩ := h.exists_axisRead_eq
  have hQF : Q * F = E := by
    rw [hFdef, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 (transpose_orthoBasis_mul_mul h.posDef_product), Matrix.one_mul]
  have hsel : (diagonal (D.factor hi)⁻¹ : Matrix (Fin (i + 1)) (Fin (i + 1)) ℝ) *
      (diagonal (D.factor hi) * timedSelection hi) * D.planeMap hi * Q = D.slopeRead ax hi := by
    rw [← Matrix.mul_assoc, diagonal_mul_diagonal]
    simp [(he _).ne', slopeRead, timedSelection_mul_planeMap h.isUnit_det, Q]
  obtain ⟨hS, hrise⟩ := h.slope_read (S := diagonal (D.factor hi) * timedSelection hi)
    (by rw [Matrix.mul_assoc]; exact h.slope) (by rw [Matrix.mul_assoc]; exact h.rise)
  rw [hsel] at hS hrise
  have hal : IsAlignedBirthForm B (a • v) (Eᵀ * D.form * E) :=
    ⟨h.aligned.symm, by rw [mulVec_smul, h.aligned.kernel, smul_zero], h.aligned.orth,
      fun c hc hc' ↦ h.aligned.neg c hc (by simpa [dotProduct_smul, ha.ne'] using hc'),
      h.aligned.pos⟩
  refine ⟨h.plane_mul_plane, h.finrank_range, h.posDef_product, h.isUnit_det, fun c ↦ ?_, ?_, ?_,
    ?_, hrise, ?_, hS, fun b ↦ ?_, hneg, hoff⟩
  · rw [hrows, transpose_mul, transpose_transpose]
    show D.plane *ᵥ (Q *ᵥ _) = Q *ᵥ _
    rw [← mulVec_mulVec _ F, mulVec_mulVec _ Q F, hQF, mulVec_mulVec _ D.plane E, h.plane_mul]
  · rw [hrows]
    exact isUnit_det_mul_transpose_frame hF (isUnit_det_diagonal_mul he h.isUnit_rows)
  · rw [hrows, haxis, rowProjection_mul_transpose hF, ← mulVec_mulVec, ← mulVec_mulVec,
      transpose_mulVec_frame_mulVec hF, rowProjection_diagonal_mul he, mulVec_smul, h.axis_span]
  · rw [hrows, haxis, dualRow_mul_transpose hF, dualRow_diagonal_mul he, dotProduct_mulVec,
      ← mulVec_transpose, transpose_mulVec_frame_mulVec hF, smul_dotProduct, dotProduct_smul]
    exact smul_pos (inv_pos.2 (he _)) (smul_pos ha h.axis_dual)
  · rw [hrows, haxis, h.formRead_eq]
    exact (hal.diagonal_mul he).extendFrame hF
  · rw [rowsRead, rowProjection_diagonal_mul he]
    have hproj : rowProjection (D.baseRows ax hi) = D.negativePart ax hi := by
      have hb : D.baseRows ax hi = B * Fᵀ := by
        have h' : diagonal (D.factor hi) * D.baseRows ax hi =
            diagonal (D.factor hi) * (B * Fᵀ) := by
          rw [← Matrix.mul_assoc _ B]; exact hrows
        funext b c
        have := congrFun (congrFun h' b) c
        simpa [Matrix.diagonal_mul, (he b).ne'] using this
      rw [hb, rowProjection_mul_transpose hF, hN]
    rw [hproj]
    funext c
    simp [baseRows, Matrix.diagonal_mul, (he b).ne']

end IsBirthRestriction

end BirthPoint

end TangleGeneral.Higher
