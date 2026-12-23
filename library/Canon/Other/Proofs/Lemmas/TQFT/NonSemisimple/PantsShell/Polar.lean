import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Lanes
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Lanes and heights along curves of the plane of the shell

A point of the upper half plane of the shell has a lane and a height, the logarithm of its
distance from the origin. Along a curve the height changes at the real part of the logarithmic
derivative; turning over the large sphere, with the direction run backwards, conjugates that
derivative.

## Main results

* `Canon.PantsShell.planePos_laneOf`, `Canon.PantsShell.turnSlice_planePos`
* `Canon.PantsShell.hasDerivAt_log_norm`
* `Canon.PantsShell.neg_fderiv_turn_slicePoint`
-/

noncomputable section

open Set Function Complex
open scoped ContDiff ComplexConjugate

namespace Canon.PantsShell

/-- Three-space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The lane of a point of the plane of the shell. -/
def laneOf (η : ℂ) : ℝ := η.im / (‖η‖ + η.re)

theorem chartInv_slicePoint (η : ℂ) :
    chartInv (slicePoint η) = !₂[-laneOf η, Real.log ‖η‖, 0] := by
  ext i
  fin_cases i <;> simp [chartInv, laneOf, norm_slicePoint, neg_div]

theorem laneOf_planePos (u w : ℝ) : laneOf (planePos u w) = u := by
  have e := congrArg (fun z : E3 ↦ z 0) (chartInv_chart !₂[-u, w, 0])
  rw [planePos]
  simpa [chart_slice, chartInv_slicePoint] using e

theorem log_norm_planePos (u w : ℝ) : Real.log ‖planePos u w‖ = w := by
  have e := congrArg (fun z : E3 ↦ z 1) (chartInv_chart !₂[-u, w, 0])
  rw [planePos]
  simpa [chart_slice, chartInv_slicePoint] using e

theorem norm_add_re_pos {η : ℂ} (h : η.im ≠ 0) : 0 < ‖η‖ + η.re := by
  have := abs_re_lt_norm.2 h
  linarith [neg_abs_le η.re]

theorem planePos_laneOf {η : ℂ} (h : η.im ≠ 0) : planePos (laneOf η) (Real.log ‖η‖) = η := by
  refine slicePoint_injective ?_
  rw [planePos, ← chart_slice, ← chartInv_slicePoint, chart_chartInv]
  simpa [norm_slicePoint] using norm_add_re_pos h

theorem laneOf_pos {η : ℂ} (h : 0 < η.im) : 0 < laneOf η :=
  div_pos h (norm_add_re_pos h.ne')

theorem ne_zero_of_im_ne_zero {η : ℂ} (h : η.im ≠ 0) : η ≠ 0 := fun e ↦ h (by simp [e])

theorem turnSlice_planePos (u w : ℝ) :
    turnSlice (planePos u w) = planePos u (2 * sphereHeight - w) := by
  refine slicePoint_injective ?_
  rw [← turn_slicePoint, planePos, ← chart_slice, turn_chart, planePos, ← chart_slice]
  simp

theorem laneOf_turnSlice {η : ℂ} (h : η.im ≠ 0) : laneOf (turnSlice η) = laneOf η := by
  conv_lhs => rw [← planePos_laneOf h]
  rw [turnSlice_planePos, laneOf_planePos]

theorem log_norm_turnSlice {η : ℂ} (h : η.im ≠ 0) :
    Real.log ‖turnSlice η‖ = 2 * sphereHeight - Real.log ‖η‖ := by
  conv_lhs => rw [← planePos_laneOf h]
  rw [turnSlice_planePos, log_norm_planePos]

/-- The height along a curve changes at the real part of the logarithmic derivative. -/
theorem hasDerivAt_log_norm {γ : ℝ → ℂ} {ζ : ℂ} {t : ℝ} (hγ : HasDerivAt γ ζ t)
    (h : (γ t).im ≠ 0) : HasDerivAt (fun s ↦ Real.log ‖γ s‖) (ζ / γ t).re t := by
  have hl := reCLM.hasFDerivAt.comp_hasDerivAt t
    (hγ.clog_real (mem_slitPlane_iff.2 (.inr h)))
  exact hl.congr_of_eventuallyEq (.of_forall fun s ↦ (log_re _).symm)

/-- Turned over and run backwards, the logarithmic derivative is conjugated. -/
theorem neg_fderiv_turn_slicePoint {η : ℂ} (h : η ≠ 0) (ζ : ℂ) :
    -fderiv ℝ turn (slicePoint η) (slicePoint ζ) =
      slicePoint (conj (ζ / η) * turnSlice η) := by
  have hγ : HasDerivAt (fun s : ℝ ↦ η + s * ζ) ζ 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul_const ζ).const_add η
  have hc : HasDerivAt (fun s : ℝ ↦ conj (η + s * ζ)) (conj ζ) 0 :=
    conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hγ
  have hc0 : conj η ≠ 0 := (map_ne_zero _).2 h
  have hne : slicePoint η ≠ 0 := fun e ↦ h (slicePoint_injective (e.trans (map_zero _).symm))
  have h1 := HasFDerivAt.comp_hasDerivAt_of_eq (f := fun s : ℝ ↦ slicePoint (η + s * ζ)) 0
    ((contDiffAt_turn hne).differentiableAt (by simp)).hasFDerivAt
    (slicePoint.hasFDerivAt.comp_hasDerivAt 0 hγ) (by simp)
  have h2 := slicePoint.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_const (0 : ℝ) (((2 + √3 : ℝ) : ℂ) ^ 2)).div hc (by simpa using hc0)))
  have e : turn ∘ (fun s : ℝ ↦ slicePoint (η + s * ζ)) =
      slicePoint ∘ fun s : ℝ ↦ ((2 + √3 : ℝ) : ℂ) ^ 2 / conj (η + s * ζ) :=
    funext fun s ↦ turn_slicePoint _
  rw [e] at h1
  rw [h1.unique h2, ← map_neg, turnSlice, map_div₀]
  congr 1
  simp
  field_simp

end Canon.PantsShell

end
