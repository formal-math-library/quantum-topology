import Canon.TangleGeneral.Higher.Proofs.Meets.Cone
import Canon.TangleGeneral.Higher.Proofs.Meets.LinearBound
import Canon.TangleGeneral.Higher.Proofs.Meets.Placed

/-!
# Squeezing the linear maps of meets

A linear map of the horizontal coordinates which multiplies the coordinates off the rows and pairs
positively on the rows is squeezed so that it keeps the coordinate of the axis: a shear along the
axis clears the row of the axis, then the axis is divided by its diagonal entry and the other
coordinates are made small, first the rows, then those off them.  The squeezed map carries planes
through the axes of the rows to planes over which members of birth height are placed.  Its straight
path from the identity stays invertible, and it depends smoothly on the map.

## Main definitions

* `TangleGeneral.Higher.IsRowPositive p A δ`: the maps which are squeezed.
* `TangleGeneral.Higher.squeezeLinear p A`: **the squeezed map.**

## Main results

* `TangleGeneral.Higher.squeezeLinear_last`: it keeps the coordinate of the axis.
* `TangleGeneral.Higher.injective_segment_squeezeLinear`: its straight path from the identity.
* `TangleGeneral.Higher.Member.isSqueezedBirth_of_squeezeLinear`: **squeezed birth members.**
* `TangleGeneral.Higher.isRowPositive_meetLinear`: the maps of dual framings.
-/

open Set HigherBord
open scoped ContDiff Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} (p : Fin (n + 2))

/-- The coordinates of the rows, without the others. -/
def rowPart : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.id ℝ _ - offRowPart p

/-- **A map to squeeze**: it multiplies the coordinates off the rows by a positive factor and pairs
positively on the rows. -/
structure IsRowPositive (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (δ : ℝ) : Prop where
  /-- The factor is positive. -/
  factor_pos : 0 < δ
  /-- It is the factor where the rows vanish. -/
  apply_of_rows : ∀ y, (∀ r, IsRow p r → y r = 0) → A y = δ • y
  /-- It pairs positively on the rows. -/
  pairing_pos : ∀ y, slopeCoords p y ≠ 0 → 0 < slopeCoords p (A y) ⬝ᵥ slopeCoords p y

variable (A : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))

/-- The diagonal entry at the axis. -/
def axisEntry : ℝ :=
  A (Pi.single (Fin.last (k + n)) 1) (Fin.last (k + n))

/-- The shear along the axis after which the map reads only the axis there. -/
def axisShift : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  ContinuousLinearMap.id ℝ _ +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (Fin.last (k + n)) -
      (axisEntry A)⁻¹ • (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) (Fin.last (k + n))).comp A).smulRight
      (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ)

/-- The map on the rows, extended by the identity off them. -/
def rowMap : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (rowPart p).comp (A.comp (rowPart p)) + offRowPart p

/-- A bound of the coordinates after the shear and the map. -/
def shiftBound : ℝ :=
  linearBound (A.comp (axisShift A))

/-- A bound of the coordinates of the points which are small after the rows are squeezed. -/
def preimageBound : ℝ :=
  8 + (((k : ℝ) + ((n : ℝ) + 1)) + 1) *
    (4 + linearBound (Ring.inverse (rowMap p A)) * (4 * axisEntry A + 9 * (1 + shiftBound A)))

/-- The factors of the squeeze. -/
def squeezeScale (r : Fin (k + (n + 1))) : ℝ :=
  if IsRow p r then (if r = Fin.last (k + n) then (axisEntry A)⁻¹ else (1 + shiftBound A)⁻¹)
  else (1 + shiftBound A * preimageBound p A)⁻¹

/-- **The squeezed map.** -/
def squeezeLinear : (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  (∑ r, squeezeScale p A r • (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (k + (n + 1)) ↦ ℝ) r).smulRight
      (Pi.single r 1 : Fin (k + (n + 1)) → ℝ)).comp (A.comp (axisShift A))

variable {p A}

/-- Its coordinates. -/
theorem squeezeLinear_apply (y : Fin (k + (n + 1)) → ℝ) (r : Fin (k + (n + 1))) :
    squeezeLinear p A y r = squeezeScale p A r * A (axisShift A y) r := by
  simp [squeezeLinear, Finset.sum_apply, Pi.single_apply, mul_comm]

/-- The coordinates of the rows, one by one. -/
theorem rowPart_apply (y : Fin (k + (n + 1)) → ℝ) (r : Fin (k + (n + 1))) :
    rowPart p y r = if IsRow p r then y r else 0 := by
  simp only [rowPart, sub_apply, ContinuousLinearMap.id_apply, Pi.sub_apply, offRowPart_apply]
  split_ifs <;> simp

/-- The shear keeps the coordinates off the axis. -/
theorem axisShift_apply_of_ne (y : Fin (k + (n + 1)) → ℝ) {r : Fin (k + (n + 1))}
    (hr : r ≠ Fin.last (k + n)) : axisShift A y r = y r := by
  simp [axisShift, hr]

/-- The shear and the map read the axis. -/
theorem apply_axisShift_last (hc : axisEntry A ≠ 0) (y : Fin (k + (n + 1)) → ℝ) :
    A (axisShift A y) (Fin.last (k + n)) = axisEntry A * y (Fin.last (k + n)) := by
  have e : axisShift A y = y + (y (Fin.last (k + n)) - (axisEntry A)⁻¹ *
      A y (Fin.last (k + n))) • Pi.single (Fin.last (k + n)) 1 := rfl
  rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold axisEntry at hc ⊢
  field_simp
  ring

/-- The coordinates of the rows have no others. -/
theorem offRowPart_rowPart (y : Fin (k + (n + 1)) → ℝ) : offRowPart p (rowPart p y) = 0 :=
  funext fun r ↦ by by_cases hr : IsRow p r <;> simp [rowPart_apply, offRowPart_apply, hr]

/-- The bound is nonnegative. -/
theorem shiftBound_nonneg : 0 ≤ shiftBound A :=
  linearBound_nonneg _

variable {δ : ℝ} (h : IsRowPositive p A δ)
include h

/-- The diagonal entry at the axis is positive. -/
theorem IsRowPositive.axisEntry_pos : 0 < axisEntry A := by
  obtain ⟨a₀, hlast⟩ := exists_slopeRow_eq (isRow_last (k := k) p)
  have hne : slopeCoords p (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) ≠ 0 :=
    fun e ↦ by simpa [slopeCoords, hlast] using congrFun e a₀
  by_contra hc
  refine (h.pairing_pos _ hne).not_ge (Finset.sum_nonpos fun a _ ↦ ?_)
  show A _ (slopeRow p a) *
    (Pi.single (Fin.last (k + n)) 1 : Fin (k + (n + 1)) → ℝ) (slopeRow p a) ≤ 0
  by_cases ha : (slopeRow p a : Fin (k + (n + 1))) = Fin.last (k + n)
  · rw [ha, Pi.single_eq_same, mul_one]
    exact not_lt.1 hc
  · simp [ha]

/-- The map keeps the coordinates of the rows apart. -/
theorem IsRowPositive.apply_rowPart (y : Fin (k + (n + 1)) → ℝ) :
    rowPart p (A y) = rowPart p (A (rowPart p y)) := by
  have e : y = rowPart p y + offRowPart p y := by simp [rowPart]
  conv_lhs => rw [e, map_add, h.apply_of_rows (offRowPart p y) fun r hr ↦ by
    simp [offRowPart_apply, hr]]
  rw [map_add, map_smul, show rowPart p (offRowPart p y) = 0 from funext fun r ↦ by
    by_cases hr : IsRow p r <;> simp [rowPart_apply, offRowPart_apply, hr], smul_zero, add_zero]

/-- The map on the rows is invertible. -/
theorem IsRowPositive.isUnit_rowMap : IsUnit (rowMap p A) := by
  have hinj : Function.Injective (rowMap p A) := (injective_iff_map_eq_zero _).2 fun y hy ↦ by
    have hoff : offRowPart p y = 0 := funext fun r ↦ by
      have e := congrFun hy r
      by_cases hr : IsRow p r
      · simp [offRowPart_apply, hr]
      · simpa [rowMap, rowPart_apply, offRowPart_apply, hr] using e
    refine eq_zero_of_slopeCoords_of_offRowPart ?_ hoff
    by_contra hne
    refine (h.pairing_pos y hne).ne' (Finset.sum_eq_zero fun a _ ↦ ?_)
    have hrp : rowPart p y = y := by simp [rowPart, hoff]
    have e := congrFun hy (slopeRow p a)
    simp only [rowMap, add_apply, ContinuousLinearMap.comp_apply, hrp, Pi.add_apply, rowPart_apply,
      offRowPart_apply, if_pos (isRow_slopeRow (k := k) a), Pi.zero_apply, add_zero] at e
    simp [slopeCoords, e]
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, LinearMap.injective_iff_surjective (f := (rowMap p A).toLinearMap).1 hinj⟩

/-- The factors are positive. -/
theorem IsRowPositive.squeezeScale_pos (r : Fin (k + (n + 1))) : 0 < squeezeScale p A r := by
  have hc := h.axisEntry_pos
  have hb := shiftBound_nonneg (A := A)
  have hl := linearBound_nonneg (Ring.inverse (rowMap p A))
  have hP : 0 ≤ preimageBound p A := by unfold preimageBound; positivity
  unfold squeezeScale
  split_ifs <;> positivity

/-- **It keeps the coordinate of the axis.** -/
theorem squeezeLinear_last (y : Fin (k + (n + 1)) → ℝ) :
    squeezeLinear p A y (Fin.last (k + n)) = y (Fin.last (k + n)) := by
  rw [squeezeLinear_apply, apply_axisShift_last h.axisEntry_pos.ne', squeezeScale,
    if_pos (isRow_last p), if_pos rfl, inv_mul_cancel_left₀ h.axisEntry_pos.ne']

/-- Where the rows vanish it is a diagonal map. -/
theorem squeezeLinear_of_rows {y : Fin (k + (n + 1)) → ℝ} (hy : ∀ r, IsRow p r → y r = 0)
    (r : Fin (k + (n + 1))) : squeezeLinear p A y r = squeezeScale p A r * (δ * y r) := by
  have e : axisShift A y = y := by
    simp [axisShift, h.apply_of_rows y hy, hy _ (isRow_last p)]
  rw [squeezeLinear_apply, e, h.apply_of_rows y hy, Pi.smul_apply, smul_eq_mul]

omit h in
/-- The rows of small coordinates are small. -/
theorem abs_squeezeLinear_lt {y : Fin (k + (n + 1)) → ℝ} (hy : ∀ r, |y r| ≤ 8)
    {r : Fin (k + (n + 1))} (hr : IsRow p r) (hne : r ≠ Fin.last (k + n)) :
    |squeezeLinear p A y r| < 8 := by
  have hb := shiftBound_nonneg (A := A)
  have hle : |A (axisShift A y) r| ≤ shiftBound A * 8 :=
    abs_apply_le_linearBound (A.comp (axisShift A)) hy r
  rw [squeezeLinear_apply, squeezeScale, if_pos hr, if_neg hne, abs_mul,
    abs_of_nonneg (by positivity), inv_mul_lt_iff₀ (by positivity)]
  linarith

/-- The rows of a preimage of bounded rows are bounded. -/
theorem abs_le_of_rowPart_le {y : Fin (k + (n + 1)) → ℝ} {M : ℝ}
    (hw : ∀ i, |rowPart p (A (axisShift A y)) i| ≤ M) {i : Fin (k + (n + 1))} (hi : IsRow p i)
    (hne : i ≠ Fin.last (k + n)) : |y i| ≤ linearBound (Ring.inverse (rowMap p A)) * M := by
  set z := axisShift A y with hz
  have e : rowMap p A (rowPart p z) = rowPart p (A z) := by
    have h₁ : rowPart p (rowPart p z) = rowPart p z := funext fun j ↦ by
      by_cases hj : IsRow p j <;> simp [rowPart_apply, hj]
    simp [rowMap, h₁, offRowPart_rowPart, ← h.apply_rowPart z]
  have hinv : Ring.inverse (rowMap p A) (rowPart p (A z)) = rowPart p z := by
    rw [← e]
    exact DFunLike.congr_fun (Ring.inverse_mul_cancel _ h.isUnit_rowMap) (rowPart p z)
  have e' := abs_apply_le_linearBound (Ring.inverse (rowMap p A)) hw i
  rwa [hinv, rowPart_apply, if_pos hi, hz, axisShift_apply_of_ne y hne] at e'

/-- The coordinates off the rows are small, where the rows after the squeeze are bounded and those
off them are bounded by the rows. -/
theorem abs_squeezeLinear_lt_of_off {y : Fin (k + (n + 1)) → ℝ}
    (hX : |y (Fin.last (k + n))| ≤ 4) (hrows : ∀ r, IsRow p r → |squeezeLinear p A y r| ≤ 9)
    (hoff : (∑ r, if IsRow p r then 0 else 3 * ((n : ℝ) + 2) * y r ^ 2) ≤
      64 + ∑ r, if IsRow p r then (if r = Fin.last (k + n) then 0 else y r ^ 2) else 0)
    {r : Fin (k + (n + 1))} (hr : ¬ IsRow p r) : |squeezeLinear p A y r| < 8 := by
  have hc := h.axisEntry_pos
  have hb := shiftBound_nonneg (A := A)
  have hl := linearBound_nonneg (Ring.inverse (rowMap p A))
  set z := axisShift A y with hz
  set M := 4 * axisEntry A + 9 * (1 + shiftBound A) with hM
  set R := 4 + linearBound (Ring.inverse (rowMap p A)) * M with hR
  have hM0 : 0 ≤ M := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hw : ∀ i, |rowPart p (A z) i| ≤ M := fun i ↦ by
    rw [rowPart_apply]
    split_ifs with hi
    · by_cases hlast : i = Fin.last (k + n)
      · rw [hlast, hz, apply_axisShift_last hc.ne', abs_mul, abs_of_pos hc]
        nlinarith
      · have e := hrows i hi
        rw [squeezeLinear_apply, squeezeScale, if_pos hi, if_neg hlast, abs_mul,
          abs_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), ← hz] at e
        linarith
    · simpa using hM0
  have hyR : ∀ i, IsRow p i → |y i| ≤ R := fun i hi ↦ by
    by_cases hlast : i = Fin.last (k + n)
    · rw [hlast]
      nlinarith [mul_nonneg hl hM0]
    · linarith [abs_le_of_rowPart_le h hw hi hlast]
  have hrowsum : (∑ i, if IsRow p i then (if i = Fin.last (k + n) then 0 else y i ^ 2) else 0) ≤
      ((k : ℝ) + ((n : ℝ) + 1)) * R ^ 2 := by
    refine (Finset.sum_le_card_nsmul _ _ (R ^ 2) fun i _ ↦ ?_).trans (le_of_eq (by simp))
    split_ifs with hi hi'
    · positivity
    · exact sq_le_sq' (abs_le.1 (hyR i hi)).1 (abs_le.1 (hyR i hi)).2
    · positivity
  have hy : ∀ i, |y i| ≤ preimageBound p A := fun i ↦ by
    show |y i| ≤ 8 + (((k : ℝ) + ((n : ℝ) + 1)) + 1) * R
    by_cases hi : IsRow p i
    · nlinarith [hyR i hi, mul_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + ((n : ℝ) + 1)) hR0]
    · have hsingle := Finset.single_le_sum
        (f := fun i ↦ if IsRow p i then 0 else 3 * ((n : ℝ) + 2) * y i ^ 2)
        (fun i _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
      simp only [if_neg hi] at hsingle
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      have hN : (1 : ℝ) ≤ (k : ℝ) + ((n : ℝ) + 1) := by
        linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
      have hsq : y i ^ 2 ≤ 3 * ((n : ℝ) + 2) * y i ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) n])
      calc y i ^ 2 ≤ 64 + ((k : ℝ) + ((n : ℝ) + 1)) * R ^ 2 := by linarith
        _ ≤ (8 + ((k : ℝ) + ((n : ℝ) + 1) + 1) * R) ^ 2 := by
          nlinarith [sq_nonneg R, mul_nonneg (by linarith : (0 : ℝ) ≤ (k : ℝ) + ((n : ℝ) + 1)) hR0]
  have hP : 0 ≤ preimageBound p A := (abs_nonneg _).trans (hy r)
  have hle : |A z r| ≤ shiftBound A * preimageBound p A :=
    abs_apply_le_linearBound (A.comp (axisShift A)) hy r
  rw [squeezeLinear_apply, squeezeScale, if_neg hr, abs_mul, abs_of_nonneg (by positivity),
    inv_mul_lt_iff₀ (by positivity), ← hz]
  nlinarith [mul_nonneg hb hP]

/-- **It is onto the rows** on the span of their axes. -/
theorem exists_squeezeLinear_eq (w : Fin (k + (n + 1)) → ℝ) :
    ∃ y, (∀ r, ¬ IsRow p r → y r = 0) ∧ ∀ r, IsRow p r → squeezeLinear p A y r = w r := by
  have hc := h.axisEntry_pos
  set t : Fin (k + (n + 1)) → ℝ := rowPart p fun r ↦ (squeezeScale p A r)⁻¹ * w r with ht
  set z := Ring.inverse (rowMap p A) t with hz
  have hmap : rowMap p A z = t :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ h.isUnit_rowMap) t
  have hzoff : ∀ r, ¬ IsRow p r → z r = 0 := fun r hr ↦ by
    have e := congrFun hmap r
    simpa [rowMap, ht, rowPart_apply, offRowPart_apply, hr] using e
  have hzrow : ∀ r, IsRow p r → A z r = (squeezeScale p A r)⁻¹ * w r := fun r hr ↦ by
    have e := congrFun hmap r
    have hrp : rowPart p z = z := funext fun i ↦ by
      by_cases hi : IsRow p i <;> simp [rowPart_apply, hi, hzoff]
    simp only [rowMap, add_apply, ContinuousLinearMap.comp_apply, hrp, Pi.add_apply, ht,
      rowPart_apply, offRowPart_apply, if_pos hr, add_zero] at e
    exact e
  set y := Function.update z (Fin.last (k + n)) (w (Fin.last (k + n))) with hy
  have hU : axisShift A y = z := by
    set d := axisShift A y (Fin.last (k + n)) - z (Fin.last (k + n))
    have e : axisShift A y = z + d • Pi.single (Fin.last (k + n)) 1 := funext fun i ↦ by
      by_cases hi : i = Fin.last (k + n)
      · simp [hi, d]
      · rw [axisShift_apply_of_ne y hi]
        simp [hy, hi]
    have h₁ := apply_axisShift_last hc.ne' y
    rw [e, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hzrow _ (isRow_last p), squeezeScale, if_pos (isRow_last p), if_pos rfl, inv_inv, hy,
      Function.update_self] at h₁
    have hd : d = 0 :=
      (mul_eq_zero.1 (show d * axisEntry A = 0 by unfold axisEntry at h₁ ⊢; linarith)).resolve_right
        hc.ne'
    simp [e, hd]
  refine ⟨y, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · have hne : r ≠ Fin.last (k + n) := fun e ↦ hr (e ▸ isRow_last p)
    simp [hy, hne, hzoff r hr]
  · rw [squeezeLinear_apply, hU, hzrow r hr, mul_inv_cancel_left₀ (h.squeezeScale_pos r).ne']

/-- **The straight path from the identity to the squeezed map is invertible.** -/
theorem injective_segment_squeezeLinear {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Function.Injective ((1 - u) • ContinuousLinearMap.id ℝ (Fin (k + (n + 1)) → ℝ) +
      u • squeezeLinear p A) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy ↦ ?_
  have heq : ∀ r, (1 - u) * y r + u * squeezeLinear p A y r = 0 := fun r ↦ congrFun hy r
  have haxis : y (Fin.last (k + n)) = 0 := by
    have e := heq (Fin.last (k + n))
    rw [squeezeLinear_last h] at e
    linarith
  have hpos : ∀ r, 0 < (1 - u) + u * (squeezeScale p A r * δ) := fun r ↦ by
    rcases hu.1.lt_or_eq with hu0 | rfl
    · nlinarith [mul_pos hu0 (mul_pos (h.squeezeScale_pos r) h.factor_pos), hu.2]
    · norm_num
  have hz : slopeCoords p y = 0 := by
    by_contra hne
    have hsq : 0 < slopeCoords p y ⬝ᵥ slopeCoords p y :=
      (Finset.sum_nonneg fun a _ ↦ mul_self_nonneg _).lt_of_ne
        fun e ↦ hne (dotProduct_self_eq_zero.1 e.symm)
    have hne' : slopeCoords p (axisShift A y) ≠ 0 := fun e ↦ hne (funext fun a ↦ by
      by_cases ha : (slopeRow p a : Fin (k + (n + 1))) = Fin.last (k + n)
      · simp [slopeCoords, ha, haxis]
      · simpa [slopeCoords, axisShift_apply_of_ne y ha] using congrFun e a)
    have hP := h.pairing_pos _ hne'
    have hεpos : 0 < (1 + shiftBound A)⁻¹ := by
      have := shiftBound_nonneg (A := A)
      positivity
    have key : (1 - u) * (slopeCoords p y ⬝ᵥ slopeCoords p y) + u * (1 + shiftBound A)⁻¹ *
        (slopeCoords p (A (axisShift A y)) ⬝ᵥ slopeCoords p (axisShift A y)) = 0 := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      show (1 - u) * (y (slopeRow p a) * y (slopeRow p a)) + u * (1 + shiftBound A)⁻¹ *
        (A (axisShift A y) (slopeRow p a) * axisShift A y (slopeRow p a)) = 0
      by_cases ha : (slopeRow p a : Fin (k + (n + 1))) = Fin.last (k + n)
      · rw [ha, haxis, apply_axisShift_last h.axisEntry_pos.ne', haxis]
        simp
      · have e := heq (slopeRow p a)
        rw [squeezeLinear_apply, squeezeScale, if_pos (isRow_slopeRow (k := k) a),
          if_neg ha] at e
        rw [axisShift_apply_of_ne y ha]
        linear_combination y (slopeRow p a) * e
    rcases hu.1.lt_or_eq with hu0 | rfl
    · nlinarith [mul_pos (mul_pos hu0 hεpos) hP, mul_nonneg (sub_nonneg.2 hu.2) hsq.le]
    · simp only [sub_zero, one_mul, zero_mul, add_zero] at key
      linarith
  have hrows : ∀ r, IsRow p r → y r = 0 := fun r hr ↦ by
    obtain ⟨a, e⟩ := exists_slopeRow_eq hr
    rw [← e]
    exact congrFun hz _
  funext r
  have e := heq r
  rw [squeezeLinear_of_rows h hrows] at e
  exact (mul_eq_zero.1 (by linear_combination e :
    ((1 - u) + u * (squeezeScale p A r * δ)) * y r = 0)).resolve_left (hpos r).ne'

omit h

/-- The shear along the axis is smooth in the map. -/
theorem contDiffAt_axisShift (h : IsRowPositive p A δ) :
    ContDiffAt ℝ ∞ (axisShift (k := k) (n := n)) A :=
  contDiffAt_const.add (ContDiffAt.smulRight (contDiffAt_const.sub
    ((((contDiff_apply ℝ ℝ _).comp (contDiff_id.clm_apply contDiff_const)).contDiffAt.inv
      h.axisEntry_pos.ne').smul (contDiffAt_const.clm_comp contDiffAt_id))) contDiffAt_const)

/-- The diagonal factors are smooth in the map. -/
theorem contDiffAt_squeezeScale (h : IsRowPositive p A δ) (r : Fin (k + (n + 1))) :
    ContDiffAt ℝ ∞ (fun A ↦ squeezeScale p A r) A := by
  have hc : ContDiff ℝ ∞ (axisEntry (k := k) (n := n)) :=
    (contDiff_apply ℝ ℝ _).comp (contDiff_id.clm_apply contDiff_const)
  have hne := h.axisEntry_pos.ne'
  have hAU := contDiffAt_id.clm_comp (contDiffAt_axisShift h)
  have hb : ContDiffAt ℝ ∞ (shiftBound (k := k) (n := n)) A :=
    contDiff_linearBound.contDiffAt.comp A hAU
  have hI : ContDiffAt ℝ ∞ (fun A ↦ Ring.inverse (rowMap p A)) A := by
    refine ContDiffAt.comp (g := Ring.inverse) (f := rowMap p) A ?_ ?_
    · obtain ⟨v, hv⟩ := h.isUnit_rowMap
      rw [← hv]
      exact contDiffAt_ringInverse ℝ v
    · exact (contDiffAt_const.clm_comp (contDiffAt_id.clm_comp contDiffAt_const)).add
        contDiffAt_const
  have hP : ContDiffAt ℝ ∞ (preimageBound p) A :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.add
      ((contDiff_linearBound.contDiffAt.comp A hI).mul ((contDiffAt_const.mul hc.contDiffAt).add
        (contDiffAt_const.mul (contDiffAt_const.add hb))))))
  have hb₁ : 1 + shiftBound A ≠ 0 := by linarith [shiftBound_nonneg (A := A)]
  by_cases hr : IsRow p r
  · by_cases hl : r = Fin.last (k + n)
    · simp only [squeezeScale, if_pos hr, if_pos hl]
      exact hc.contDiffAt.inv hne
    · simp only [squeezeScale, if_pos hr, if_neg hl]
      exact (contDiffAt_const.add hb).inv hb₁
  · have hne' : 1 + shiftBound A * preimageBound p A ≠ 0 := by
      have := h.squeezeScale_pos r
      simp only [squeezeScale, if_neg hr, inv_pos] at this
      exact this.ne'
    simp only [squeezeScale, if_neg hr]
    exact (contDiffAt_const.add (hb.mul hP)).inv hne'

/-- **It depends smoothly on the map.** -/
theorem contDiffAt_squeezeLinear (h : IsRowPositive p A δ) :
    ContDiffAt ℝ ∞ (squeezeLinear p) A :=
  ContDiffAt.clm_comp (ContDiffAt.sum fun r _ ↦
    ContDiffAt.smul (f := fun A ↦ squeezeScale p A r) (contDiffAt_squeezeScale h r)
      contDiffAt_const) (contDiffAt_id.clm_comp (contDiffAt_axisShift h))

/-- The maps of dual framings with positive factors are squeezed. -/
theorem isRowPositive_meetLinear {D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)}
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing p 1 D L z) {δ : ℝ} (hδ : 0 < δ) :
    IsRowPositive p (meetLinear p D L δ) δ where
  factor_pos := hδ
  apply_of_rows y hy := by
    have hs : slopeCoords p y = 0 := funext fun a ↦ hy _ (isRow_slopeRow a)
    have ho : offRowPart p y = y := funext fun r ↦ by
      by_cases hr : IsRow p r
      · rw [offRowPart_apply, if_pos hr, hy r hr]
      · rw [offRowPart_apply, if_neg hr]
    simp [meetLinear, hs, ho]
  pairing_pos y hy := by
    have h := h1 _ hy
    rw [slopeCoords_meetLinear]
    simp only [meetPairing, Matrix.one_mulVec] at h
    exact h

namespace Member

variable {l : ℕ} {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} {M : Member k (n + 1) l}
  {D : ExtSimplex l → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {B : ExtSimplex l → (Fin (k + (n + 1)) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
  {δ : ExtSimplex l → ℝ}

/-- **Members of birth height over squeezed images are squeezed births**, so they are placed. -/
theorem isSqueezedBirth_of_squeezeLinear (hD : ∀ s, HasRowAxes p (D s))
    (hheight : ∀ τ (s : ExtSimplex l), M.height (τ, s.1) = flatHeight p μ (D s τ, s.1))
    (hB : ∀ s, IsRowPositive p (B s) (δ s))
    (hdir : ∀ (s : ExtSimplex l) τ, M.dir s.1 τ = squeezeLinear p (B s) (D s τ)) :
    M.IsSqueezedBirth p μ D where
  hasRowAxes := hD
  height_eq := hheight
  onto s w := by
    obtain ⟨y, hy, hw⟩ := exists_squeezeLinear_eq (hB s) w
    choose e he using fun r : {r // IsRow (k := k) p r} ↦ hD s r.1 r.2
    refine ⟨∑ r : {r // IsRow (k := k) p r}, y r.1 • e r, fun r hr ↦ ?_⟩
    have hv : D s (∑ r : {r // IsRow (k := k) p r}, y r.1 • e r) = y := funext fun i ↦ by
      simp only [map_sum, map_smul, he, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hi : IsRow p i
      · rw [Finset.sum_eq_single ⟨i, hi⟩
          (fun b _ hb ↦ if_neg fun (e' : i = b.1) ↦ hb (Subtype.ext e'.symm)) (by simp)]
        simp
      · rw [hy i hi]
        exact Finset.sum_eq_zero fun b _ ↦ if_neg fun (e' : i = b.1) ↦ hi (e' ▸ b.2)
    rw [hdir, hv, hw r hr]
  axis s τ := by rw [hdir, squeezeLinear_last (hB s)]
  offRows s τ hτ r hr := by rw [hdir, squeezeLinear_of_rows (hB s) hτ, hτ r hr, mul_zero, mul_zero]
  small_rows s τ hz hX hs r hr hne := by
    rw [hdir]
    refine abs_squeezeLinear_lt (fun i ↦ ?_) hr hne
    by_cases hi : IsRow p i
    · by_cases hl : i = Fin.last (k + n)
      · rw [hl]; linarith
      · exact (hs i hi hl).le
    · simp [hz i hi]
  small_off s τ hX hrows hoff r hr := by
    rw [hdir]
    exact abs_squeezeLinear_lt_of_off (hB s) hX (fun i hi ↦ by rw [← hdir]; exact hrows i hi)
      hoff hr

end Member

end TangleGeneral.Higher
