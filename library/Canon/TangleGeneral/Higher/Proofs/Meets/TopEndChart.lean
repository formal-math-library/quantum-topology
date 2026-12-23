import Canon.TangleGeneral.Higher.Proofs.Birth.BirthFrame
import Canon.TangleGeneral.Higher.Proofs.Meets.TopFieldsProducer

/-!
# Charts of the planes at the end at the top axis

At the top axis the rows read at the end are coordinates on the plane.  An axis in the plane of
unit coordinate along the axis has unit last coordinate, so shearing these coordinates carries the
last direction to it: this gives a natural chart of the plane, and lifted along a slope the
velocities at which the marks at the end are read.

## Main definitions

* `TangleGeneral.Higher.topEndChart b D L δ v`: **the chart.**
* `TangleGeneral.Higher.topEndVelocity b D L δ v a`: the velocities.

## Main results

* `TangleGeneral.Higher.topEndChart_spec`: **it is one, and the last direction goes to the axis.**
-/

open Matrix
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} (b : Bool) (D : (Fin (n + 2) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))
  (L : (Fin (rowCount (Fin.last (n + 1))) → ℝ) →L[ℝ] (Fin (n + 2) → ℝ)) (δ : ℝ)
  (v : Fin (k + (n + 1)) → ℝ)

/-- **The chart of the plane at the end with the last direction at the axis.** -/
def topEndChart : Matrix (Fin (k + (n + 1))) (Fin (n + 2)) ℝ :=
  topEndFraming b D L δ * (topEndRead b D * topEndFraming b D L δ)⁻¹ *
    (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).updateCol (Fin.last (n + 1)) (topEndRead b D *ᵥ v)

/-- **The velocities over the chart**: its lifts along a slope. -/
def topEndVelocity (a : ℝ) : Coord (n + 2) →L[ℝ] (Fin (k + (n + 2)) → ℝ) :=
  LinearMap.toContinuousLinearMap ((slopeLift (k := k) (n := n + 1) (Fin.last (k + n)) a *
    topEndChart b D L δ v).mulVecLin)

/-- The horizontal part of the velocities is the chart. -/
theorem horizontal_topEndVelocity (a : ℝ) (τ : Coord (n + 2)) :
    horizontal k (n + 1) (topEndVelocity b D L δ v a τ) = topEndChart b D L δ v *ᵥ τ := by
  show horizontal k (n + 1) ((slopeLift _ a * topEndChart b D L δ v) *ᵥ τ) = _
  rw [← mulVec_mulVec, slopeLift_mulVec, map_add, map_smul, horizontal_horizontalIncl,
    horizontal_lastUnit, smul_zero, add_zero]

/-- They are lifts along the slope. -/
theorem topEndVelocity_eq_slopeLift {ax : Fin (k + (n + 1))} (hax : ax = Fin.last (k + n))
    (a : ℝ) (τ : Coord (n + 2)) : topEndVelocity b D L δ v a τ =
      slopeLift ax a *ᵥ horizontal k (n + 1) (topEndVelocity b D L δ v a τ) := by
  rw [horizontal_topEndVelocity, hax, mulVec_mulVec]
  rfl

variable {b D L δ v} (hD : Function.Injective D)
  (h1 : ∀ z, z ≠ 0 → 0 < meetPairing (k := k) (Fin.last (n + 1)) 1 D L z) (hδ : 0 < δ)
  (hv : ∃ z, D z = v) (hunit : v (Fin.last (k + n)) = 1)
include hD h1 hδ hv hunit

/-- **The chart spans the plane injectively and its last direction goes to the axis.** -/
theorem topEndChart_spec :
    Function.Injective (fun τ ↦ topEndChart b D L δ v *ᵥ τ) ∧
      (∀ τ, ∃ z, topEndFraming b D L δ *ᵥ z = topEndChart b D L δ v *ᵥ τ) ∧
      (∀ z, ∃ τ, topEndChart b D L δ v *ᵥ τ = topEndFraming b D L δ *ᵥ z) ∧
        topEndChart b D L δ v *ᵥ Pi.single (Fin.last (n + 1)) 1 = v := by
  set P := topEndFraming b D L δ with hPdef
  set E := topEndRead b D
  set M := (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ).updateCol (Fin.last (n + 1)) (E *ᵥ v)
  have hEP : IsUnit (E * P).det := isUnit_det_topEndRead_mul b hD h1 hδ
  have hlast : (E *ᵥ v) (Fin.last (n + 1)) = 1 := by
    rw [show (E *ᵥ v) (Fin.last (n + 1)) = (topSlopeMatrix 1 *ᵥ v) (Fin.last (n + 1)) by
        simp only [E, topEndRead, updateRow_mulVec]
        exact Function.update_of_ne (by simp [Fin.ext_iff]) _ _,
      show Fin.last (n + 1) = (Fin.last n).succ from (Fin.succ_last n).symm,
      topSlopeMatrix_mulVec_succ, one_mulVec]
    exact hunit
  have hM : IsUnit M.det := by
    rw [← cramer_apply, cramer_one]
    show IsUnit ((E *ᵥ v) (Fin.last (n + 1)))
    rw [hlast]
    exact isUnit_one
  have hEC : E * topEndChart b D L δ v = M := by
    rw [topEndChart, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hEP, Matrix.one_mul]
  refine ⟨fun τ τ' e ↦ ?_, fun τ ↦ ⟨(E * P)⁻¹ *ᵥ (M *ᵥ τ), ?_⟩,
    fun z ↦ ⟨M⁻¹ *ᵥ ((E * P) *ᵥ z), ?_⟩, ?_⟩
  · refine mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 hM) ?_
    rw [← hEC, ← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (E *ᵥ ·) e
  · rw [mulVec_mulVec, mulVec_mulVec]
    rfl
  · show (P * (E * P)⁻¹ * M) *ᵥ _ = _
    rw [← mulVec_mulVec, mulVec_mulVec _ M, mul_nonsing_inv _ hM, one_mulVec, mulVec_mulVec,
      Matrix.mul_assoc, nonsing_inv_mul _ hEP, Matrix.mul_one]
  · obtain ⟨z, rfl⟩ := hv
    obtain ⟨w, hw⟩ : D z ∈ LinearMap.range P.mulVecLin := by
      rw [hPdef, range_topEndFraming b hD h1 hδ]
      exact ⟨z, rfl⟩
    have hw' : P *ᵥ w = D z := hw
    show (P * (E * P)⁻¹ * M) *ᵥ _ = D z
    rw [← mulVec_mulVec, show M *ᵥ Pi.single (Fin.last (n + 1)) 1 = E *ᵥ D z by
      rw [mulVec_single_one]
      funext i
      simp [M], ← hw', mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      nonsing_inv_mul _ hEP, Matrix.mul_one]

end TangleGeneral.Higher

end
