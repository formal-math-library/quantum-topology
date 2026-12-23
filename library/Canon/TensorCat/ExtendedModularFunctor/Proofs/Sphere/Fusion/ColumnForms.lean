/-
The column of the pairing in a fusion.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Basic
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.Fusion.CubeForms

/-!
# The column of the pairing in a fusion

The arc runs from the foot of the left ball through the seam to that of the right ball.  About
its axis the column is read in the straight coordinates of the two strands, and about the middle
of the arc the two readings are one affine map of the column, so that the pairing sits straight
between the two strands.

## Main definitions

* `BordismPresentation.ModularFunctor.FusionShape.arcLeft`, `arcRight`: the images of the axis
  with its coordinates below and above the seam.
* `BordismPresentation.ModularFunctor.FusionShape.columnMap`: the affine map about the middle.

## Main results

* `BordismPresentation.ModularFunctor.FusionShape.leftAxis_arcPlace`, `rightAxis_arcPlace`: the
  readings are that affine map.
-/

open scoped ContDiff Topology
open Set RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Coordinates about the axis of the column. -/
def columnCoord : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (1 / 2) (fun _ => 1) (fun _ => 1) id

/-- The place in the arc of coordinates about the axis. -/
theorem arcPlace_columnCoord (v : ℂ) (t : ℝ) :
    arcPlace (1 / 4) (columnCoord (v, t)) =
      ((⟨v.re / 16, v.im / 16⟩ : ℂ), 1 + (t - 1 / 2) / 2) := by
  refine Prod.ext ?_ rfl
  apply Complex.ext <;> simp [arcPlace, columnCoord, straightCoord] <;> ring

/-- The places in the arc in coordinates of the column. -/
theorem arcPlace_apply (z : ℝ × ℝ × ℝ) :
    arcPlace (1 / 4) z =
      ((⟨(z.2.1 - 1 / 2) / 16, -((z.1 - 1 / 2) / 16)⟩ : ℂ), 1 + (z.2.2 - 1 / 2) / 2) := by
  refine Prod.ext ?_ rfl
  apply Complex.ext <;> simp [arcPlace] <;> ring

/-- The height in the handle over the left foot. -/
def leftArcHeight (t : ℝ) : ℝ :=
  2 + (t - 1 / 2) / 2

/-- The height in the handle over the right foot. -/
def rightArcHeight (t : ℝ) : ℝ :=
  2 - (t - 1 / 2) / 2

theorem hasDerivAt_leftArcHeight (t : ℝ) : HasDerivAt leftArcHeight (1 / 2) t := by
  exact (((hasDerivAt_id t).sub_const (1 / 2)).div_const 2).const_add 2

theorem hasDerivAt_rightArcHeight (t : ℝ) : HasDerivAt rightArcHeight (-(1 / 2)) t := by
  exact (((hasDerivAt_id t).sub_const (1 / 2)).div_const 2).const_sub 2

theorem contDiff_leftArcHeight : ContDiff ℝ ∞ leftArcHeight :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _)

theorem contDiff_rightArcHeight : ContDiff ℝ ∞ rightArcHeight :=
  contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const _)

namespace FusionShape

variable (σ : FusionShape)

/-- The image of the axis with its coordinates up to the seam. -/
def arcLeft : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (3 / 4) (fun t => σ.leftFactor (leftArcHeight t) / 128)
    (fun t => σ.leftFactor (leftArcHeight t) * σ.axisWidth (leftArcHeight t) / 16)
    fun t => seamHeight (leftArcHeight t)

/-- The image of the axis with its coordinates from the seam on. -/
def arcRight : ℂ × ℝ → ℝ × ℝ × ℝ :=
  straightCoord (3 / 4) (fun t => σ.rightFactor (strandHeight (rightArcHeight t)) / 128)
    (fun t => σ.wE * σ.rightFactor (strandHeight (rightArcHeight t)) /
      (256 * σ.bandWidth (strandHeight (rightArcHeight t))))
    fun t => strandHeight (rightArcHeight t)

theorem leftAxis_arcLeft (v : ℂ) (t : ℝ) :
    σ.leftAxis (⟨v.re / 16, v.im / 16⟩, leftArcHeight t) = σ.arcLeft (v, t) := by
  simp only [leftAxis, arcLeft, straightCoord]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring

theorem rightAxis_arcRight (v : ℂ) (t : ℝ) :
    σ.rightAxis (⟨-(v.re / (256 * σ.bandWidth (strandHeight (rightArcHeight t)))), v.im / 16⟩,
      rightArcHeight t) = σ.arcRight (v, t) := by
  simp only [rightAxis, arcRight, straightCoord]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> dsimp only <;> ring

theorem contDiff_axisWidth : ContDiff ℝ ∞ σ.axisWidth :=
  contDiff_const.add (contDiff_const.mul contDiff_leftStep)

theorem axisWidth_pos (H : ℝ) : 0 < σ.axisWidth H := by
  have h := (leftStep_mem H)
  have := σ.left_mem.1
  have := σ.left_lt_wE
  simp only [axisWidth]
  nlinarith [h.1]

/-- Below the seam the coordinates run upwards. -/
theorem axisCoord_arcLeft (t : ℝ) : AxisCoord σ.arcLeft t ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have hH := contDiff_leftArcHeight
  refine axisCoord_straightCoord ((σ.contDiff_leftFactor.comp hH).div_const _)
    (((σ.contDiff_leftFactor.comp hH).mul (σ.contDiff_axisWidth.comp hH)).div_const _)
    (contDiff_seamHeight.comp hH) (k := deriv seamHeight (leftArcHeight t) * (1 / 2))
    (div_pos (lt_of_lt_of_le one_pos (σ.leftFactor_mem _).1) (by norm_num))
    (div_ne_zero (mul_ne_zero (lt_of_lt_of_le one_pos (σ.leftFactor_mem _).1).ne'
      (σ.axisWidth_pos _).ne') (by norm_num))
    (mul_pos (deriv_seamHeight_pos _) (by norm_num)) one_ne_zero ?_
  rw [mul_one]
  exact (contDiff_seamHeight.differentiable (by simp) _).hasDerivAt.comp t
    (hasDerivAt_leftArcHeight t)

/-- Above the seam the coordinates run upwards. -/
theorem axisCoord_arcRight (t : ℝ) : AxisCoord σ.arcRight t ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  have hH := contDiff_strandHeight.comp contDiff_rightArcHeight
  have hb : ∀ s, 256 * σ.bandWidth (strandHeight (rightArcHeight s)) ≠ 0 := fun s =>
    mul_ne_zero (by norm_num) (σ.bandWidth_pos _).ne'
  refine axisCoord_straightCoord ((σ.contDiff_rightFactor.comp hH).div_const _)
    ((contDiff_const.mul (σ.contDiff_rightFactor.comp hH)).div
      (contDiff_const.mul (σ.contDiff_bandWidth.comp hH)) hb)
    hH (k := deriv strandHeight (rightArcHeight t) * (-(1 / 2)))
    (div_pos (lt_of_lt_of_le one_pos (σ.rightFactor_mem _).1) (by norm_num))
    (div_ne_zero (mul_ne_zero σ.wE_pos.ne' (lt_of_lt_of_le one_pos (σ.rightFactor_mem _).1).ne')
      (hb t))
    (mul_pos_of_neg_of_neg (deriv_strandHeight_neg _) (by norm_num)) one_ne_zero ?_
  rw [mul_one]
  exact (contDiff_strandHeight.differentiable (by simp) _).hasDerivAt.comp t
    (hasDerivAt_rightArcHeight t)

/-- The affine map of the column about the middle of the arc. -/
def columnMap (z : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + (z.1 - 1 / 2) / (16 * σ.wE), 3 / 4 + (z.2.1 - 1 / 2) / 2,
    37 / 64 + (z.2.2 - 1 / 2) / 32)

theorem contDiff_columnMap : ContDiff ℝ ∞ σ.columnMap := by
  unfold columnMap
  fun_prop

theorem bijective_fderiv_columnMap (z : ℝ × ℝ × ℝ) :
    Function.Bijective (fderiv ℝ σ.columnMap z) := by
  set L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((16 * σ.wE)⁻¹ • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      (((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
        ((32 : ℝ)⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) with hL
  have h : HasFDerivAt σ.columnMap L z := by
    have e : σ.columnMap = fun x => L x +
        (1 / 2 - 1 / 2 / (16 * σ.wE), 3 / 4 - 1 / 2 / 2, 37 / 64 - 1 / 2 / 32) := by
      funext x
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [columnMap, hL] <;> ring
    rw [e]
    exact L.hasFDerivAt.add_const _
  rw [h.fderiv]
  refine Function.bijective_iff_has_inverse.2
    ⟨fun x => (16 * σ.wE * x.1, 2 * x.2.1, 32 * x.2.2), fun x => ?_, fun x => ?_⟩ <;>
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [hL] <;> field_simp [σ.wE_pos.ne']

/-- The reading from the left foot about the middle. -/
theorem leftAxis_arcPlace (hl : σ.left = 1 / 16) {z : ℝ × ℝ × ℝ}
    (hz : 7 / 8 ≤ (arcPlace (1 / 4) z).2) :
    σ.leftAxis ((arcPlace (1 / 4) z).1, 1 + (arcPlace (1 / 4) z).2) = σ.columnMap z := by
  rw [arcPlace_apply] at hz ⊢
  simp only at hz ⊢
  have hs : leftStep (1 + (1 + (z.2.2 - 1 / 2) / 2)) = 1 := leftStep_of_ge (by linarith)
  simp only [leftAxis, straightCoord, leftFactor, axisWidth, hs, hl,
    seamHeight_of_ge (show 7 / 4 ≤ 1 + (1 + (z.2.2 - 1 / 2) / 2) by linarith)]
  have := σ.wE_pos.ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [columnMap] <;> field_simp <;> ring

/-- The reading from the right foot about the middle. -/
theorem rightAxis_arcPlace {z : ℝ × ℝ × ℝ}
    (hz : (arcPlace (1 / 4) z).2 ≤ 11 / 10) :
    σ.rightAxis (⟨-(arcPlace (1 / 4) z).1.re, (arcPlace (1 / 4) z).1.im⟩,
      3 - (arcPlace (1 / 4) z).2) = σ.columnMap z := by
  rw [arcPlace_apply] at hz ⊢
  simp only at hz ⊢
  have hH : strandHeight (3 - (1 + (z.2.2 - 1 / 2) / 2)) = 37 / 64 + (z.2.2 - 1 / 2) / 32 := by
    rw [strandHeight_of_ge (by linarith)]
    ring
  simp only [rightAxis, straightCoord, hH,
    σ.rightFactor_of_le (show 37 / 64 + (z.2.2 - 1 / 2) / 32 ≤ 117 / 200 by linarith)]
  have := σ.wE_pos.ne'
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [columnMap] <;> field_simp <;> ring

/-- About the middle the straight part of the strand has the width of the disc. -/
theorem bandWidth_arc (hr : σ.right = 1 / 16) {u : ℝ} (hu : u ≤ 11 / 10) :
    σ.bandWidth (strandHeight (3 - u)) = 1 / 16 := by
  rw [strandHeight_of_ge (by linarith), σ.bandWidth_of_le (by linarith), hr]

end FusionShape

end BordismPresentation.ModularFunctor

end
