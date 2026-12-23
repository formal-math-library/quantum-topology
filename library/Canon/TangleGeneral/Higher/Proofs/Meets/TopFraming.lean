import Canon.TangleGeneral.Higher.Proofs.Birth.TopSlope
import Canon.TangleGeneral.Higher.Proofs.Meets.EndForm
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopMarks

/-!
# The framing at the end at the top axis

At the top axis one coordinate of the plane has no row.  It runs along the line of the plane where
the rows vanish, on which the cofactors of the rows give a vector of either sign; the others are
those of the dual framing.  This framing spans the plane, so the rest of a point of the plane
vanishes and the model at the scale of the flat weights is the flat height there.

## Main definitions

* `TangleGeneral.Higher.topAxisVector b D`: the vector of the line, of either sign.
* `TangleGeneral.Higher.topEndFraming b D L δ`: **the framing at the end.**
* `TangleGeneral.Higher.topSlopeMatrix g`, `topEndRead b D`: the slopes and the rows read at the
  end.

## Main results

* `TangleGeneral.Higher.range_topEndFraming`: **it spans the plane.**
* `TangleGeneral.Higher.topEndForm_eq_flatHeight`: **the model is the flat height on the plane.**
-/

open Matrix Set
open TangleGeneral.Generation (chirality)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The vector of the line where the rows vanish, of either sign, with its square the inverse of
the weight of the coordinates off the rows. -/
def topAxisVector (b : Bool) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Fin (k + (n + 1)) → ℝ :=
  (chirality b * lineScale D / (3 * ((n : ℝ) + 2))) • lineVector D

/-- **The framing at the end at the top axis**: the vector of the line at the factor, then the
dual framing. -/
def topEndFraming (b : Bool) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (δ : ℝ) :
    Matrix (Fin (k + (n + 1))) (Fin (n + 2)) ℝ :=
  Matrix.of fun r j ↦ if j = 0 then δ * topAxisVector b D r
    else D (L (Pi.single (rowAt (Fin.last (n + 1)) j) 1)) r

/-- The rows at the top axis of a matrix, with the first one twice. -/
def topSlopeMatrix (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ) :
    Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ :=
  slopeMatrix (Fin.last (n + 1)) g

/-- The rows read at the end: the orthogonal coefficient on the line and the coordinates of the
rows. -/
def topEndRead (b : Bool) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)) :
    Matrix (Fin (n + 2)) (Fin (k + (n + 1))) ℝ :=
  (topSlopeMatrix 1).updateRow 0 ((3 * ((n : ℝ) + 2)) • topAxisVector b D)

/-- At the top axis the coordinates with rows are all but the first. -/
theorem rowIndex_top_ne_zero (a : Fin (rowCount (Fin.last (n + 1)))) :
    rowIndex (Fin.last (n + 1)) a ≠ 0 := fun e ↦ by
  have := congrArg Fin.val e
  simp [rowIndex, rowCount_eq] at this

/-- Each of them is one of a row. -/
theorem exists_rowIndex_top {j : Fin (n + 2)} (hj : j ≠ 0) :
    ∃ a, rowIndex (Fin.last (n + 1)) a = j :=
  exists_rowIndex_eq ⟨Fin.le_last _, by
    have := Fin.val_ne_zero_iff.2 hj
    simp only [Fin.val_last]
    omega⟩

/-- The row of a coordinate with a row. -/
theorem rowAt_rowIndex_top (a : Fin (rowCount (Fin.last (n + 1)))) :
    rowAt (Fin.last (n + 1)) (rowIndex (Fin.last (n + 1)) a) = a :=
  Fin.ext (show (a : ℕ) + _ - _ = a by omega)

/-- A sum over the coordinates is the term of the first and those of the rows. -/
theorem sum_rowIndex_top (f : Fin (n + 2) → ℝ) :
    ∑ j, f j = f 0 + ∑ a, f (rowIndex (Fin.last (n + 1)) a) := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ (0 : Fin (n + 2)))]
  congr 1
  refine (Finset.sum_bij' (fun a _ ↦ rowIndex (Fin.last (n + 1)) a)
    (fun j _ ↦ rowAt (Fin.last (n + 1)) j)
    (fun a _ ↦ Finset.mem_erase.2 ⟨rowIndex_top_ne_zero a, Finset.mem_univ _⟩)
    (fun _ _ ↦ Finset.mem_univ _) (fun a _ ↦ rowAt_rowIndex_top a) (fun j hj ↦ ?_)
    fun _ _ ↦ rfl).symm
  obtain ⟨a, rfl⟩ := exists_rowIndex_top (Finset.mem_erase.1 hj).1
  rw [rowAt_rowIndex_top]

/-- A vector without first coordinate and coordinates of rows is zero. -/
theorem eq_zero_of_rowIndex_top {z : Fin (n + 2) → ℝ} (h₀ : z 0 = 0)
    (h : z ∘ rowIndex (Fin.last (n + 1)) = 0) : z = 0 := funext fun j ↦ by
  rcases eq_or_ne j 0 with rfl | hj
  · exact h₀
  · obtain ⟨a, rfl⟩ := exists_rowIndex_top hj
    exact congrFun h a

/-- A matrix reads the slopes at the coordinates with rows. -/
theorem topSlopeMatrix_mulVec (g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ)
    (y : Fin (k + (n + 1)) → ℝ) (a : Fin (rowCount (Fin.last (n + 1)))) :
    (topSlopeMatrix g *ᵥ y) (rowIndex (Fin.last (n + 1)) a) =
      slopeCoords (Fin.last (n + 1)) (g *ᵥ y) a :=
  (congrFun (slopeMatrix_mulVec (Fin.last (n + 1)) g y) _).trans
    (congrArg (slopeCoords (Fin.last (n + 1)) (g *ᵥ y)) (rowAt_rowIndex_top a))

/-- The values of the map after the shear. -/
theorem shearedMap_apply {p : Fin (n + 2)} (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
    (L : (Fin (rowCount p) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (δ : ℝ) (y : Fin (k + (n + 1)) → ℝ) :
    shearedMap D L δ y =
      D (L (slopeCoords p (axisShift (meetLinear p D L δ) y))) + δ • offRowPart p y := by
  simp only [shearedMap, ContinuousLinearMap.comp_apply, meetLinear, _root_.add_apply,
    _root_.smul_apply]
  exact congrArg (_ + δ • ·) (offRowPart_axisShift _ y)

variable (b : Bool) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ))

/-- The rows vanish on the vector. -/
theorem slopeCoords_topAxisVector :
    slopeCoords (Fin.last (n + 1)) (topAxisVector b D) = 0 := by
  refine funext fun a ↦ ?_
  have e := congrFun (readRows_lineVector D) (rowIndex (Fin.last (n + 1)) a)
  rw [readRows_rowIndex, Pi.zero_apply] at e
  simp [slopeCoords, topAxisVector, e]

/-- The values of the framing. -/
theorem topEndFraming_mulVec (δ : ℝ) (z : Fin (n + 2) → ℝ) :
    topEndFraming b D L δ *ᵥ z =
      (z 0 * δ) • topAxisVector b D + D (L (z ∘ rowIndex (Fin.last (n + 1)))) := by
  funext r
  simp only [mulVec, dotProduct]
  rw [sum_rowIndex_top fun j ↦ topEndFraming b D L δ r j * z j]
  simp only [topEndFraming, Matrix.of_apply, if_pos, if_neg (rowIndex_top_ne_zero _),
    rowAt_rowIndex_top, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  · ring
  · conv_rhs => rw [pi_eq_sum_univ' (z ∘ rowIndex (Fin.last (n + 1)))]
    simp [mul_comm]

/-- **The slopes of a dual framing pair positively where the coordinate without row vanishes.** -/
theorem timedPairing_topEndFraming {g : Matrix (Fin (k + (n + 1))) (Fin (k + (n + 1))) ℝ}
    (h : ∀ z, z ≠ 0 → 0 < meetPairing (Fin.last (n + 1)) g D L z) (δ : ℝ) {z : Fin (n + 2) → ℝ}
    (hz : z ≠ 0) (h₀ : z 0 = 0) :
    0 < slopeCoords (Fin.last (n + 1)) (g *ᵥ (topEndFraming b D L δ *ᵥ z)) ⬝ᵥ
      (z ∘ rowIndex (Fin.last (n + 1))) := by
  rw [topEndFraming_mulVec, h₀, zero_mul, zero_smul, zero_add]
  exact h _ fun e ↦ hz (eq_zero_of_rowIndex_top h₀ e)

/-- The first row at the end reads the orthogonal coefficient. -/
theorem topEndRead_mulVec_zero (v : Fin (k + (n + 1)) → ℝ) :
    (topEndRead b D *ᵥ v) 0 = 3 * ((n : ℝ) + 2) * (topAxisVector b D ⬝ᵥ v) := by
  rw [topEndRead, updateRow_mulVec, Function.update_self, smul_dotProduct, smul_eq_mul]

/-- The others read the rows. -/
theorem topEndRead_mulVec_rowIndex (v : Fin (k + (n + 1)) → ℝ)
    (a : Fin (rowCount (Fin.last (n + 1)))) :
    (topEndRead b D *ᵥ v) (rowIndex (Fin.last (n + 1)) a) =
      slopeCoords (Fin.last (n + 1)) v a := by
  rw [topEndRead, updateRow_mulVec, Function.update_of_ne (rowIndex_top_ne_zero a),
    topSlopeMatrix_mulVec, one_mulVec]

variable {D L}

/-- The rows on a dual framing of unchanged coordinates are independent. -/
theorem eq_zero_of_slopeCoords_dual
    (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z)
    {z : Fin (rowCount (Fin.last (n + 1))) → ℝ}
    (hz : slopeCoords (Fin.last (n + 1)) (D (L z)) = 0) : z = 0 := by
  by_contra hne
  refine (h1 z hne).ne' (Finset.sum_eq_zero fun a _ ↦ ?_)
  rw [one_mulVec, show D (L z) (slopeRow (Fin.last (n + 1)) a) = 0 from congrFun hz a, zero_mul]

variable {δ : ℝ} (hD : Function.Injective D)
  (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z)

include hD h1

/-- The vector is not zero. -/
theorem topAxisVector_ne_zero : topAxisVector b D ≠ 0 := by
  let Φ : (Fin (n + 2) → ℝ) →ₗ[ℝ] (Fin (rowCount (Fin.last (n + 1))) → ℝ) :=
    (slopeCoords (Fin.last (n + 1))).toLinearMap.comp D.toLinearMap
  have honto := LinearMap.injective_iff_surjective.1
    ((injective_iff_map_eq_zero (Φ.comp L.toLinearMap)).2 fun z hz ↦
      eq_zero_of_slopeCoords_dual h1 hz)
  obtain ⟨κ, hκ, hκ0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := Φ) (by simp [rowCount_eq]))
  have hu : IsUnit (Matrix.of (Matrix.vecCons κ (rowMatrix D))) := by
    refine mulVec_surjective_iff_isUnit.1 fun w ↦ ?_
    obtain ⟨z, hz⟩ := honto (w ∘ rowIndex (Fin.last (n + 1)))
    refine ⟨L z + ((w 0 - κ ⬝ᵥ L z) / (κ ⬝ᵥ κ)) • κ, funext fun j ↦ ?_⟩
    cases j using Fin.cases with
    | zero =>
      show κ ⬝ᵥ _ = w 0
      rw [dotProduct_add, dotProduct_smul, smul_eq_mul,
        div_mul_cancel₀ _ (dotProduct_self_pos hκ0).ne', add_sub_cancel]
    | succ j =>
      show rowMatrix D j ⬝ᵥ _ = w j.succ
      obtain ⟨a, ha⟩ := exists_rowIndex_top (Fin.succ_ne_zero j)
      refine (readRows_succ_eq D _ j).symm.trans ?_
      rw [← ha, readRows_rowIndex, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
        show D κ (slopeRow (Fin.last (n + 1)) a) = 0 from congrFun (LinearMap.mem_ker.1 hκ) a,
        smul_zero, add_zero]
      exact congrFun hz a
  have hne : lineVector D ≠ 0 := fun h ↦ by
    have h0 : rowCofactors D = 0 := hD (h.trans (map_zero D).symm)
    have hdet := ((isUnit_iff_isUnit_det _).1 hu).ne_zero
    simp [← sum_mul_rowCofactors, h0] at hdet
  have hpos : 0 < ∑ r, lineVector D r ^ 2 := by
    simpa [dotProduct, sq] using dotProduct_self_pos hne
  refine smul_ne_zero (div_ne_zero (mul_ne_zero ?_ ?_) (by positivity)) hne
  · cases b <;> simp [chirality]
  · exact (div_pos (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 hpos)).ne'

/-- Its square. -/
theorem topAxisVector_dotProduct_self :
    topAxisVector b D ⬝ᵥ topAxisVector b D = (3 * ((n : ℝ) + 2))⁻¹ := by
  have hne : lineVector D ≠ 0 := fun h ↦ topAxisVector_ne_zero b hD h1 (by simp [topAxisVector, h])
  have hpos : 0 < ∑ r, lineVector D r ^ 2 := by
    simpa [dotProduct, sq] using dotProduct_self_pos hne
  have hK : 0 < 3 * ((n : ℝ) + 2) := by positivity
  rw [topAxisVector, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    show lineVector D ⬝ᵥ lineVector D = ∑ r, lineVector D r ^ 2 by simp [dotProduct, sq],
    lineScale]
  have hb : chirality b * chirality b = 1 := by cases b <;> simp [chirality]
  have e₁ := Real.mul_self_sqrt hK.le
  have e₂ := Real.mul_self_sqrt hpos.le
  set K := 3 * ((n : ℝ) + 2)
  set S := ∑ r, lineVector D r ^ 2
  have hs := (Real.sqrt_pos.2 hpos).ne'
  field_simp
  linear_combination (S * K) * hb + (S * chirality b ^ 2) * e₁ - K * e₂

variable (hδ : 0 < δ)
include hδ

/-- **The framing is injective.** -/
theorem injective_topEndFraming :
    Function.Injective fun z ↦ topEndFraming b D L δ *ᵥ z := by
  intro v w e
  have h0 : topEndFraming b D L δ *ᵥ (v - w) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 e
  rw [topEndFraming_mulVec] at h0
  have hs := congrArg (slopeCoords (Fin.last (n + 1))) h0
  rw [map_add, map_smul, slopeCoords_topAxisVector, smul_zero, zero_add, map_zero] at hs
  have hz := eq_zero_of_slopeCoords_dual h1 hs
  rw [hz, map_zero, map_zero, add_zero, smul_eq_zero, mul_eq_zero] at h0
  rcases h0 with (h0 | h0) | h0
  · exact sub_eq_zero.1 (eq_zero_of_rowIndex_top h0 hz)
  · exact absurd h0 hδ.ne'
  · exact absurd h0 (topAxisVector_ne_zero b hD h1)

/-- **It spans the plane.** -/
theorem range_topEndFraming :
    LinearMap.range (topEndFraming b D L δ).mulVecLin = LinearMap.range D.toLinearMap := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨(z 0 * δ) • ((chirality b * lineScale D / (3 * ((n : ℝ) + 2))) • rowCofactors D) +
      L (z ∘ rowIndex (Fin.last (n + 1))), ?_⟩
    show D _ = _ *ᵥ z
    rw [topEndFraming_mulVec, map_add, map_smul, map_smul]
    rfl
  · rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hD,
      LinearMap.finrank_range_of_inj (f := (topEndFraming b D L δ).mulVecLin)
        (injective_topEndFraming b hD h1 hδ)]

/-- The rows read at the end are independent on it. -/
theorem isUnit_det_topEndRead_mul :
    IsUnit (topEndRead b D * topEndFraming b D L δ).det := by
  refine (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 fun v w e ↦ ?_)
  refine sub_eq_zero.1 ?_
  set z := v - w
  have h0 : topEndRead b D *ᵥ (topEndFraming b D L δ *ᵥ z) = 0 := by
    rw [mulVec_mulVec, mulVec_sub, sub_eq_zero]
    exact e
  have hs : slopeCoords (Fin.last (n + 1)) (D (L (z ∘ rowIndex (Fin.last (n + 1))))) = 0 := by
    funext a
    have h := congrFun h0 (rowIndex (Fin.last (n + 1)) a)
    rwa [topEndRead_mulVec_rowIndex, topEndFraming_mulVec, map_add, map_smul,
      slopeCoords_topAxisVector, smul_zero, zero_add] at h
  have hz := eq_zero_of_slopeCoords_dual h1 hs
  have h := congrFun h0 0
  rw [topEndRead_mulVec_zero, topEndFraming_mulVec, hz, map_zero, map_zero, add_zero,
    dotProduct_smul, topAxisVector_dotProduct_self b hD h1, smul_eq_mul, Pi.zero_apply] at h
  have hK : (3 * ((n : ℝ) + 2)) ≠ 0 := by positivity
  refine eq_zero_of_rowIndex_top ?_ hz
  field_simp at h
  exact (mul_eq_zero.1 (by linear_combination h : z 0 * δ = 0)).resolve_right hδ.ne'

/-- **The rows at the end**: the orthogonal coefficient on the line and the sheared rows. -/
theorem dualRows_topEndFraming (y : Fin (k + (n + 1)) → ℝ) :
    let B := dualRows (topEndRead b D) (topEndFraming b D L δ)
    (B *ᵥ shearedMap D L δ y) 0 =
        3 * ((n : ℝ) + 2) * (topAxisVector b D ⬝ᵥ offRowPart (Fin.last (n + 1)) y) ∧
      (B *ᵥ shearedMap D L δ y) ∘ rowIndex (Fin.last (n + 1)) =
        slopeCoords (Fin.last (n + 1)) (axisShift (meetLinear (Fin.last (n + 1)) D L δ) y) := by
  intro B
  set e := topAxisVector b D
  set K : ℝ := 3 * ((n : ℝ) + 2)
  set t : ℝ := K * (e ⬝ᵥ offRowPart (Fin.last (n + 1)) y)
  set z := slopeCoords (Fin.last (n + 1))
    (axisShift (meetLinear (Fin.last (n + 1)) D L δ) y)
  let w : Fin (n + 2) → ℝ := fun j ↦ if j = 0 then t else z (rowAt (Fin.last (n + 1)) j)
  have hw : w ∘ rowIndex (Fin.last (n + 1)) = z := funext fun a ↦ by
    simp [w, rowIndex_top_ne_zero, rowAt_rowIndex_top]
  have hP : topEndFraming b D L δ *ᵥ w = (t * δ) • e + D (L z) := by
    rw [topEndFraming_mulVec, hw]
    simp [w, e]
  have hoff : slopeCoords (Fin.last (n + 1)) (offRowPart (Fin.last (n + 1)) y) = 0 :=
    funext fun a ↦ by
      show offRowPart (Fin.last (n + 1)) y (slopeRow (Fin.last (n + 1)) a) = 0
      rw [offRowPart_apply, if_pos (isRow_slopeRow a)]
  have hE : topEndRead b D *ᵥ (shearedMap D L δ y - topEndFraming b D L δ *ᵥ w) = 0 := by
    rw [shearedMap_apply, hP, show D (L z) + δ • offRowPart (Fin.last (n + 1)) y -
      ((t * δ) • e + D (L z)) = δ • (offRowPart (Fin.last (n + 1)) y - t • e) by module]
    funext j
    rcases eq_or_ne j 0 with rfl | hj
    · rw [topEndRead_mulVec_zero, dotProduct_smul, dotProduct_sub, dotProduct_smul,
        topAxisVector_dotProduct_self b hD h1]
      simp only [smul_eq_mul, Pi.zero_apply, t, K, e]
      field_simp
      ring
    · obtain ⟨a, rfl⟩ := exists_rowIndex_top hj
      rw [topEndRead_mulVec_rowIndex, map_smul, map_sub, map_smul, hoff, slopeCoords_topAxisVector]
      simp
  have hB : B *ᵥ shearedMap D L δ y = w := by
    have h := sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans hE)
    rw [show B = dualRows _ _ from rfl, dualRows, ← mulVec_mulVec, h, mulVec_mulVec,
      mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ (isUnit_det_topEndRead_mul b hD h1 hδ),
      one_mulVec]
  rw [hB]
  exact ⟨if_pos rfl, hw⟩

/-- **The plane has no rest.** -/
theorem rest_topEndFraming {x : Fin (k + (n + 1)) → ℝ} (hx : x ∈ range D) :
    x - (topEndFraming b D L δ * dualRows (topEndRead b D) (topEndFraming b D L δ)) *ᵥ x = 0 := by
  obtain ⟨z, rfl⟩ : x ∈ LinearMap.range (topEndFraming b D L δ).mulVecLin := by
    rw [range_topEndFraming b hD h1 hδ]
    exact hx
  rw [mulVecLin_apply, mulVec_mulVec, Matrix.mul_assoc,
    dualRows_mul (isUnit_det_topEndRead_mul b hD h1 hδ), Matrix.mul_one, sub_self]

/-- **The model at the end is the flat height on the plane**, at the top axis. -/
theorem topEndForm_eq_flatHeight {l : ℕ} (μ : ℝ × (Fin (l + 1) → ℝ) → ℝ)
    {y : Fin (k + (n + 1)) → ℝ} (hy : shearedMap D L δ y ∈ range D) (u : Fin (l + 1) → ℝ) :
    let x := shearedMap D L δ y
    let B := dualRows (topEndRead b D) (topEndFraming b D L δ)
    let z := x - (topEndFraming b D L δ * B) *ᵥ x
    flatHeight (Fin.last (n + 1)) μ (y, u) = μ (y (Fin.last (k + n)), u) +
      6 * ((n : ℝ) + 2) / 2 * (z ⬝ᵥ meetEndProduct D L δ *ᵥ z - (3 * ((n : ℝ) + 2))⁻¹ *
        (B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) (Fin.last (n + 1)) * (B *ᵥ x) (Fin.last (n + 1)))) := by
  intro x B z
  obtain ⟨h0, hs⟩ := dualRows_topEndFraming b hD h1 hδ y
  set e := topAxisVector b D
  set K : ℝ := 3 * ((n : ℝ) + 2) with hK
  set t : ℝ := K * (e ⬝ᵥ offRowPart (Fin.last (n + 1)) y)
  have hzero : z = 0 := rest_topEndFraming b hD h1 hδ hy
  have hx : x = topEndFraming b D L δ *ᵥ (B *ᵥ x) := by
    rw [mulVec_mulVec]
    exact sub_eq_zero.1 hzero
  have hoff : offRowPart (Fin.last (n + 1)) y = t • e := by
    rw [topEndFraming_mulVec, hs, h0] at hx
    have hxs := shearedMap_apply D L δ y
    rw [show x = _ from hxs, add_comm ((t * δ) • e), add_right_inj, mul_comm t δ, mul_smul] at hx
    exact smul_right_injective _ hδ.ne' hx
  have hs' : ∀ a, (B *ᵥ x) (rowIndex (Fin.last (n + 1)) a) =
      axisShift (meetLinear (Fin.last (n + 1)) D L δ) y (slopeRow (Fin.last (n + 1)) a) :=
    congrFun hs
  obtain ⟨a₀, ha₀⟩ : ∃ a, (slopeRow (Fin.last (n + 1)) a : Fin (k + (n + 1))) = Fin.last (k + n) :=
    exists_slopeRow_eq (isRow_last (Fin.last (n + 1)))
  have hlast : rowIndex (Fin.last (n + 1)) a₀ = Fin.last (n + 1) := Fin.ext (by
    have := congrArg Fin.val ha₀
    simp [slopeRow, rowIndex, rowCount_eq] at this ⊢
    omega)
  have hsq : B *ᵥ x ⬝ᵥ B *ᵥ x - (B *ᵥ x) (Fin.last (n + 1)) * (B *ᵥ x) (Fin.last (n + 1)) =
      t * t +
        (y ⬝ᵥ rowPart (Fin.last (n + 1)) y - y (Fin.last (k + n)) * y (Fin.last (k + n))) := by
    set Y := axisShift (meetLinear (Fin.last (n + 1)) D L δ) y
    have hsplit : B *ᵥ x ⬝ᵥ B *ᵥ x =
        t * t + slopeCoords (Fin.last (n + 1)) Y ⬝ᵥ slopeCoords (Fin.last (n + 1)) Y := by
      rw [dotProduct, sum_rowIndex_top fun j ↦ (B *ᵥ x) j * (B *ᵥ x) j, h0]
      simp only [hs']
      rfl
    have hL : (B *ᵥ x) (Fin.last (n + 1)) = Y (Fin.last (k + n)) := by
      rw [← ha₀, ← hs', hlast]
    have hrow : ∀ v : Fin (k + (n + 1)) → ℝ,
        v ⬝ᵥ rowPart (Fin.last (n + 1)) v - v (Fin.last (k + n)) * v (Fin.last (k + n)) =
          ∑ r ∈ Finset.univ.erase (Fin.last (k + n)), v r * rowPart (Fin.last (n + 1)) v r :=
      fun v ↦ by
        rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
          (rowPart_apply (p := Fin.last (n + 1)) v _).trans (if_pos (isRow_last _))]
        rfl
    rw [hsplit, hL, slopeCoords_dotProduct, add_sub_assoc, hrow, hrow]
    refine congrArg (t * t + ·) (Finset.sum_congr rfl fun r hr ↦ ?_)
    have hr' : Y r = y r := axisShift_apply_of_ne y (Finset.mem_erase.1 hr).1
    rw [rowPart_apply, rowPart_apply, hr']
  rw [hzero, mulVec_zero, dotProduct_zero, hsq]
  have hee : e ⬝ᵥ e = K⁻¹ := topAxisVector_dotProduct_self b hD h1
  have hK0 : K ≠ 0 := by positivity
  have htt : offRowPart (Fin.last (n + 1)) y ⬝ᵥ offRowPart (Fin.last (n + 1)) y =
      t * t * K⁻¹ := by
    rw [hoff, smul_dotProduct, dotProduct_smul, hee, smul_eq_mul, smul_eq_mul]
    ring
  show μ (y (Fin.last (k + n)), u) + _ = _
  rw [sum_flatWeight_eq_dotProduct, restSign, if_pos rfl, htt, ← hK]
  field_simp
  ring

omit hδ

/-- **The framing is smooth** in frame, dual framing and factor. -/
theorem contDiffAt_topEndFraming {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {D' : P → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ)}
    {L' : P → (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)} {δ' : P → ℝ}
    {u : P} (hD' : ContDiffAt ℝ ∞ D' u) (hL' : ContDiffAt ℝ ∞ L' u) (hδ' : ContDiffAt ℝ ∞ δ' u)
    (eD : D' u = D) (r : Fin (k + (n + 1))) (j : Fin (n + 2)) :
    ContDiffAt ℝ ∞ (fun v ↦ topEndFraming b (D' v) (L' v) (δ' v) r j) u := by
  simp only [topEndFraming, Matrix.of_apply]
  have happ : ∀ (v : P → Fin (n + 2) → ℝ), ContDiffAt ℝ ∞ v u → ∀ r,
      ContDiffAt ℝ ∞ (fun y ↦ D' y (v y) r) u := fun v hv r ↦
    contDiffAt_pi.1 (hD'.clm_apply hv) r
  split_ifs with hj
  · have hcof : ContDiffAt ℝ ∞ (fun y ↦ rowCofactors (D' y)) u :=
      contDiffAt_pi.2 fun i ↦ contDiffAt_const.mul (contDiffAt_det fun a c ↦
        (contDiff_apply ℝ ℝ a.succ).contDiffAt.comp u ((readRows (Fin.last (n + 1))).contDiff
          |>.contDiffAt.comp u (hD'.clm_apply contDiffAt_const)))
    have hv : ∀ r, ContDiffAt ℝ ∞ (fun y ↦ lineVector (D' y) r) u := happ _ hcof
    have hne : lineVector D ≠ 0 := fun h ↦
      topAxisVector_ne_zero b hD h1 (by simp [topAxisVector, h])
    have hpos : 0 < ∑ r, lineVector (D' u) r ^ 2 := by
      rw [eD]
      simpa [dotProduct, sq] using dotProduct_self_pos hne
    simp only [topAxisVector, lineScale, Pi.smul_apply, smul_eq_mul]
    exact hδ'.mul (((contDiffAt_const.mul (contDiffAt_const.div
      ((ContDiffAt.sum fun i _ ↦ (hv i).pow 2).sqrt hpos.ne') (Real.sqrt_pos.2 hpos).ne')).div_const
        _).mul (hv r))
  · exact happ _ (hL'.clm_apply contDiffAt_const) r

end TangleGeneral.Higher

end
