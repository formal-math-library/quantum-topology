import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.Shift

/-!
# The inverse of a shift and the isotopy of a shift

The inverse of a shift along an axis is again a shift of the same intervals, and the shift at
growing stages is an isotopy of the positions whose pullback at the stage one is the inverse.  The
differential of a shift adds a multiple of the axis, by the differential of the shift function.

## Main definitions

* `TangleGeneral.Higher.IsShift.move hW`: the isotopy.

## Main results

* `TangleGeneral.Higher.IsShift.isShift_shiftBack`: **the inverse is a shift.**
* `TangleGeneral.Higher.IsShift.hasFDerivAt_shiftPoint`: the differential.
-/

open Set Filter HigherBord
open TangleGeneral.Generation (AmbientMove positionCoords)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {d l m : ℕ} {K : Fin d → ℕ} {I : ∀ i, IntSimplex (K i) l} {a : Fin d}
  {W : (Fin d → ℝ) × ExtSimplex l → ℝ}

namespace IsShift

variable (hW : IsShift I a W)
include hW

/-- **The differential of a shift.** -/
theorem hasFDerivAt_shiftPoint (s : ExtSimplex l) (y : Fin d → ℝ) :
    HasFDerivAt (shiftPoint a W s) (ContinuousLinearMap.id ℝ (Fin d → ℝ) +
      (fderiv ℝ (fun y ↦ W (y, s)) y).smulRight (Pi.single a 1 : Fin d → ℝ)) y :=
  (hasFDerivAt_id y).add ((hW.differentiableAt y s).hasFDerivAt.smul_const _)

/-- The inverse shifts back. -/
theorem shiftPoint_shiftBack_eq (s : ExtSimplex l) (y : Fin d → ℝ) :
    shiftPoint a (shiftBack a W) s y = Function.invFun (shiftPoint a W s) y := by
  obtain ⟨x, rfl⟩ := (hW.bijective_shiftPoint s).surjective y
  rw [hW.shiftPoint_shiftBack, Function.leftInverse_invFun (hW.bijective_shiftPoint s).injective x]

/-- Forth and back. -/
theorem shiftPoint_shiftPoint_shiftBack (s : ExtSimplex l) (y : Fin d → ℝ) :
    shiftPoint a W s (shiftPoint a (shiftBack a W) s y) = y := by
  rw [hW.shiftPoint_shiftBack_eq]
  exact Function.rightInverse_invFun (hW.bijective_shiftPoint s).surjective y

/-- Where nothing is shifted nothing is shifted back. -/
theorem shiftBack_eq_zero {y : Fin d → ℝ} {s : ExtSimplex l} (h : W (y, s) = 0) :
    shiftBack a W (y, s) = 0 := by
  have hy : shiftPoint a W s y = y := by simp [shiftPoint, h]
  have hi : Function.invFun (shiftPoint a W s) y = y := by
    conv_lhs => rw [← hy]
    exact Function.leftInverse_invFun (hW.bijective_shiftPoint s).injective y
  simp [shiftBack, hi]

/-- **The inverse of a shift is a shift.** -/
theorem isShift_shiftBack : IsShift I a (shiftBack a W) := by
  obtain ⟨Θ, U, -, hU, hUΘ, hΘU, -, hΘ⟩ := hW.exists_changes
  have hT : ∀ (s : ExtSimplex l) y, Θ (y, (s.1, 1)) = shiftPoint a W s y := fun s y ↦ by
    simp [hΘ, shiftPoint, Real.smoothTransition.one]
  have hinv : ∀ (s : ExtSimplex l) y, Function.invFun (shiftPoint a W s) y = U (y, (s.1, 1)) :=
    fun s y ↦ by
      conv_lhs => rw [← hΘU y (s.1, 1), hT]
      exact Function.leftInverse_invFun (hW.bijective_shiftPoint s).injective _
  let G : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ := fun p ↦ U (p.1, (p.2, 1)) a - p.1 a
  have hG : ContDiff ℝ ∞ G := ((contDiff_pi.1
    (hU.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))) a).sub
      ((contDiff_apply ℝ ℝ a).comp contDiff_fst)
  have hGb : ∀ y (s : ExtSimplex l), G (y, s.1) = shiftBack a W (y, s) := fun y s ↦ by
    simp [G, shiftBack, hinv]
  refine ⟨⟨G, hG, hGb⟩, fun y s ↦ ?_, fun i j y s h₁ h₂ ↦ ?_, fun s₀ ↦ ?_⟩
  · set x := shiftPoint a (shiftBack a W) s y with hx
    have hxy : shiftPoint a W s x = y := hW.shiftPoint_shiftPoint_shiftBack s y
    have hd : DifferentiableAt ℝ (fun y ↦ shiftBack a W (y, s)) y := by
      simp only [← hGb]
      exact ((hG.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) y
    have hback : HasFDerivAt (shiftPoint a (shiftBack a W) s)
        (ContinuousLinearMap.id ℝ (Fin d → ℝ) +
          (fderiv ℝ (fun y ↦ shiftBack a W (y, s)) y).smulRight (Pi.single a 1 : Fin d → ℝ)) y :=
      (hasFDerivAt_id y).add (hd.hasFDerivAt.smul_const _)
    have hcomp := (hxy.symm ▸ hback).comp x (hW.hasFDerivAt_shiftPoint s x)
    rw [show shiftPoint a (shiftBack a W) s ∘ shiftPoint a W s = id from
      funext (hW.shiftPoint_shiftBack s), hxy] at hcomp
    have h := congrFun (DFunLike.congr_fun (hcomp.unique (hasFDerivAt_id x)) (Pi.single a 1)) a
    simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same,
      smul_eq_mul, mul_one, map_add, map_smul] at h
    have hp := hW.slope x s
    by_contra hle
    nlinarith [mul_nonpos_of_nonneg_of_nonpos
      (by linarith : 0 ≤ 1 + fderiv ℝ (fun y ↦ W (y, s)) x (Pi.single a 1))
      (by linarith : 1 + fderiv ℝ (fun y ↦ shiftBack a W (y, s)) y (Pi.single a 1) ≤ 0)]
  · filter_upwards [hW.near_wall i j y s h₁ h₂] with p hp
    exact hW.shiftBack_eq_zero hp
  · obtain ⟨R, hR⟩ := hW.bounded s₀
    refine ⟨R, ?_⟩
    filter_upwards [hR] with s hs y hy
    exact hW.shiftBack_eq_zero (hs y hy)

/-- Shifting back twice is the shift. -/
theorem shiftBack_shiftBack : shiftBack a (shiftBack a W) = W := by
  funext ⟨y, s⟩
  have hb := hW.isShift_shiftBack
  have h : Function.invFun (shiftPoint a (shiftBack a W) s) y = shiftPoint a W s y := by
    conv_lhs => rw [← hW.shiftPoint_shiftBack s y]
    exact Function.leftInverse_invFun (hb.bijective_shiftPoint s).injective _
  show Function.invFun (shiftPoint a (shiftBack a W) s) y a - y a = W (y, s)
  simp [h, shiftPoint]

/-- **The isotopy of a shift**: at the stage one it pulls back by the inverse. -/
def move : AmbientMove 0 d l :=
  AmbientMove.ofCoordinates hW.exists_changes.choose hW.exists_changes.choose_spec.choose
    hW.exists_changes.choose_spec.choose_spec.1 hW.exists_changes.choose_spec.choose_spec.2.1
    hW.exists_changes.choose_spec.choose_spec.2.2.1
    hW.exists_changes.choose_spec.choose_spec.2.2.2.1 fun y w ↦ by
      obtain ⟨-, -, hUΘ, -, h₀, -⟩ := hW.exists_changes.choose_spec.choose_spec
      conv_lhs => rw [← h₀ y w]
      exact hUΘ y (w, 0)

/-- The pullback of the isotopy at the stage one shifts back. -/
theorem pullback_move (x : Total 0 d l) :
    hW.move.pullback x = (x.1, shiftPoint a (shiftBack a W) x.2.2 x.2.1, x.2.2) := by
  obtain ⟨-, -, hUΘ, hΘU, -, hΘ⟩ := hW.exists_changes.choose_spec.choose_spec
  refine (AmbientMove.pullback_ofCoordinates ..).trans (Prod.ext rfl (Prod.ext ?_ rfl))
  refine (hW.bijective_shiftPoint x.2.2).injective ?_
  rw [hW.shiftPoint_shiftPoint_shiftBack]
  have h := hΘU x.2.1 (x.2.2.1, 1)
  rwa [hΘ, Real.smoothTransition.one, one_smul] at h

/-- The isotopy at the stage one moves points by the shift. -/
theorem invFun_move (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    hW.move.invFun s 1 v =
      (positionCoords 0 d).symm (0, shiftPoint a W s (positionCoords 0 d v).2) := by
  obtain ⟨-, -, -, -, -, hΘ⟩ := hW.exists_changes.choose_spec.choose_spec
  show (positionCoords 0 d).symm (0, _) = _
  rw [hΘ, Real.smoothTransition.one, one_smul]
  rfl

end IsShift

end TangleGeneral.Higher
