import Canon.TangleGeneral.Higher.Proofs.Cover.Shear.ShiftBack
import Canon.TangleGeneral.Higher.Proofs.Meets.LinearMove

/-!
# The maps of tangent vectors along a shift

A shear adds to the coordinate of an axis a linear function.  At each point the differential of a
shift is a shear, and it is joined to the identity by shears whose factor is the stage over a mean
of the two scales, so that the maps of the shift and those of its inverse at the shifted point are
inverse at every stage.  Labels follow these maps.

## Main definitions

* `TangleGeneral.Higher.shearTimes a p`: the shear of a linear function.
* `TangleGeneral.Higher.shearFactor x t`: the factor at a stage.
* `TangleGeneral.Higher.shiftMaps a W s y`: the maps at a point, back to the identity.

## Main results

* `TangleGeneral.Higher.IsShift.shiftMaps_shiftBack_mul`: **those of the inverse are inverse.**
-/

open Set Filter HigherBord
open TangleGeneral.Generation (positionCoords)
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {d l m : ℕ}

/-- **The shear of a linear function along an axis.** -/
def shearTimes (a : Fin d) (p : (Fin d → ℝ) →L[ℝ] ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.id ℝ (Fin d → ℝ) + p.smulRight (Pi.single a 1 : Fin d → ℝ)

/-- The value of a shear. -/
theorem shearTimes_apply (a : Fin d) (p : (Fin d → ℝ) →L[ℝ] ℝ) (y : Fin d → ℝ) :
    shearTimes a p y = y + p y • Pi.single a 1 :=
  rfl

/-- Shears are continuous in the linear function. -/
theorem continuous_shearTimes (a : Fin d) : Continuous (shearTimes a) :=
  continuous_const.add ((ContinuousLinearMap.smulRightL ℝ (Fin d → ℝ) (Fin d → ℝ)).continuous₂.comp
    (continuous_id.prodMk continuous_const))

/-- The product of two shears along one axis. -/
theorem shearTimes_mul (a : Fin d) (p q : (Fin d → ℝ) →L[ℝ] ℝ) :
    shearTimes a q * shearTimes a p = shearTimes a (p + q + q (Pi.single a 1) • p) := by
  refine ContinuousLinearMap.ext fun y ↦ ?_
  simp only [mul_apply_eq_comp, shearTimes_apply, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul]
  module

/-- It is continuous. -/
theorem continuous_timesEuclid : Continuous (timesEuclid (d := d)) :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

/-- The factor of a shear at a stage: the stage over a mean of the square root of the scale and
one. -/
def shearFactor (x t : ℝ) : ℝ :=
  t / ((1 - t) * Real.sqrt (1 + x) + t)

/-- The mean is positive. -/
theorem shearFactor_den_pos {x t : ℝ} (hx : -1 < x) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < (1 - t) * Real.sqrt (1 + x) + t := by
  have hr : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.2 (by linarith)
  rcases ht.1.lt_or_eq with h | rfl
  · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hr.le]
  · simpa using hr

/-- The factors of a shear and of its inverse give inverse shears. -/
theorem shearFactor_inverse {x x' t : ℝ} (hx : -1 < x) (ht : t ∈ Icc (0 : ℝ) 1)
    (hxx : (1 + x) * (1 + x') = 1) :
    shearFactor x t * (1 + x) = shearFactor x' t * (1 + shearFactor x t * x) := by
  have h1 : 0 < 1 + x := by linarith
  have hx' : -1 < x' := by nlinarith
  have hd := shearFactor_den_pos hx ht
  have hd' := shearFactor_den_pos hx' ht
  have hr : Real.sqrt (1 + x') = (Real.sqrt (1 + x))⁻¹ := by
    rw [← Real.sqrt_inv, eq_inv_of_mul_eq_one_right hxx]
  have hsq : Real.sqrt (1 + x) ^ 2 = 1 + x := Real.sq_sqrt h1.le
  have hr0 : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.2 h1
  rw [hr] at hd'
  unfold shearFactor
  rw [hr]
  clear hr
  generalize Real.sqrt (1 + x) = r at hd hd' hsq hr0 ⊢
  obtain rfl : x = r ^ 2 - 1 := by linarith
  have hd'' : 1 - t + t * r ≠ 0 := fun h ↦ hd'.ne' (by
    rw [show (1 - t) * r⁻¹ + t = (1 - t + t * r) * r⁻¹ by field_simp, h, zero_mul])
  field_simp
  ring

/-- **The maps of tangent vectors at a point of a shift**, run back to the identity. -/
def shiftMaps (a : Fin d) (W : (Fin d → ℝ) × ExtSimplex l → ℝ) (s : ExtSimplex l)
    (y : Fin d → ℝ) (τ : unitInterval) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  timesEuclid (shearTimes a
    (shearFactor (fderiv ℝ (fun y ↦ W (y, s)) y (Pi.single a 1)) (1 - τ) •
      fderiv ℝ (fun y ↦ W (y, s)) y))

variable {K : Fin d → ℕ} {I : ∀ i, IntSimplex (K i) l} {a : Fin d}
  {W : (Fin d → ℝ) × ExtSimplex l → ℝ}

/-- They end at the identity. -/
theorem shiftMaps_one (s : ExtSimplex l) (y : Fin d → ℝ) : shiftMaps a W s y 1 = 1 := by
  rw [shiftMaps, Set.Icc.coe_one, sub_self, shearFactor, zero_div, zero_smul, ← timesEuclid_one]
  exact congrArg timesEuclid (ContinuousLinearMap.ext fun u ↦ by simp [shearTimes_apply])

/-- Where the differential vanishes they are the identity. -/
theorem shiftMaps_of_fderiv_eq_zero {s : ExtSimplex l} {y : Fin d → ℝ}
    (h : fderiv ℝ (fun y ↦ W (y, s)) y = 0) (τ : unitInterval) : shiftMaps a W s y τ = 1 := by
  rw [shiftMaps, h, smul_zero, ← timesEuclid_one]
  exact congrArg timesEuclid (ContinuousLinearMap.ext fun u ↦ by simp [shearTimes_apply])

/-- The maps at the stage one are the differential of the shift. -/
theorem shiftMaps_zero (s : ExtSimplex l) (y : Fin d → ℝ) :
    shiftMaps a W s y 0 = timesEuclid (shearTimes a (fderiv ℝ (fun y ↦ W (y, s)) y)) := by
  simp [shiftMaps, shearFactor]

namespace IsShift

variable (hW : IsShift I a W)
include hW

/-- The differential of the shift function is continuous in position and parameter. -/
theorem continuous_fderiv : Continuous fun q : (Fin d → ℝ) × ExtSimplex l ↦
    fderiv ℝ (fun y ↦ W (y, q.2)) q.1 := by
  obtain ⟨G, hG, hGW⟩ := hW.smooth
  simp only [← hGW]
  refine (((hG.continuous_fderiv (by simp)).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).clm_comp
      (continuous_const (y := ContinuousLinearMap.inl ℝ (Fin d → ℝ) (Fin (l + 1) → ℝ)))).congr
    fun q ↦ ?_
  exact ((hG.differentiable (by simp) (q.1, q.2.1)).hasFDerivAt.comp (g := G) q.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) q.1 q.2.1)).fderiv.symm

/-- The maps are continuous in point, parameter and stage together. -/
theorem continuous_shiftMaps : Continuous fun q : ((Fin d → ℝ) × ExtSimplex l) × unitInterval ↦
    shiftMaps a W q.1.2 q.1.1 q.2 := by
  have hp : Continuous fun q : ((Fin d → ℝ) × ExtSimplex l) × unitInterval ↦
      fderiv ℝ (fun y ↦ W (y, q.1.2)) q.1.1 := hW.continuous_fderiv.comp continuous_fst
  have ht : Continuous fun q : ((Fin d → ℝ) × ExtSimplex l) × unitInterval ↦ 1 - (q.2 : ℝ) :=
    continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  refine continuous_timesEuclid.comp ((continuous_shearTimes a).comp
    (Continuous.smul (ht.div₀ (((continuous_const.sub ht).mul
      (Real.continuous_sqrt.comp (continuous_const.add (hp.clm_apply continuous_const)))).add ht)
        fun q ↦ ?_) hp))
  exact (shearFactor_den_pos (hW.slope _ _) ⟨sub_nonneg.2 q.2.2.2, by linarith [q.2.2.1]⟩).ne'

/-- The differentials of the inverse. -/
theorem fderiv_shiftBack (s : ExtSimplex l) (y : Fin d → ℝ) :
    (1 + fderiv ℝ (fun y ↦ W (y, s)) y (Pi.single a 1)) •
        fderiv ℝ (fun z ↦ shiftBack a W (z, s)) (shiftPoint a W s y) =
      -fderiv ℝ (fun y ↦ W (y, s)) y := by
  set p := fderiv ℝ (fun y ↦ W (y, s)) y
  set q := fderiv ℝ (fun z ↦ shiftBack a W (z, s)) (shiftPoint a W s y)
  have hd := (hW.isShift_shiftBack.differentiableAt (shiftPoint a W s y) s).hasFDerivAt.comp y
    (hW.hasFDerivAt_shiftPoint s y)
  have hneg : (fun z ↦ shiftBack a W (z, s)) ∘ shiftPoint a W s = fun z ↦ -W (z, s) :=
    funext fun z ↦ by
      have h := congrFun (hW.shiftPoint_shiftBack s z) a
      simp only [shiftPoint, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
        mul_one] at h
      simp only [Function.comp_apply, shiftPoint]
      linarith
  rw [hneg] at hd
  have he := hd.unique (hW.differentiableAt y s).hasFDerivAt.fun_neg
  refine ContinuousLinearMap.ext fun u ↦ ?_
  have hu := DFunLike.congr_fun he u
  have ha := DFunLike.congr_fun he (Pi.single a 1)
  simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, smul_eq_mul,
    neg_apply] at hu ha
  simp only [smul_apply, smul_eq_mul, neg_apply]
  linear_combination (1 + p (Pi.single a 1)) * hu - p u * ha

/-- The inverse has the inverse scale along the axis. -/
theorem fderiv_shiftBack_axis (s : ExtSimplex l) (y : Fin d → ℝ) :
    (1 + fderiv ℝ (fun y ↦ W (y, s)) y (Pi.single a 1)) *
        (1 + fderiv ℝ (fun z ↦ shiftBack a W (z, s)) (shiftPoint a W s y) (Pi.single a 1)) = 1 := by
  have h := DFunLike.congr_fun (hW.fderiv_shiftBack s y) (Pi.single a 1)
  simp only [smul_apply, smul_eq_mul, neg_apply] at h
  linarith

/-- **The maps of the inverse at the shifted point are inverse.** -/
theorem shiftMaps_shiftBack_mul (s : ExtSimplex l) (y : Fin d → ℝ) (τ : unitInterval) :
    shiftMaps a (shiftBack a W) s (shiftPoint a W s y) τ * shiftMaps a W s y τ = 1 := by
  rw [shiftMaps, shiftMaps, timesEuclid_mul, ← timesEuclid_one, shearTimes_mul]
  refine congrArg timesEuclid (ContinuousLinearMap.ext fun u ↦ ?_)
  set p := fderiv ℝ (fun y ↦ W (y, s)) y
  set q := fderiv ℝ (fun z ↦ shiftBack a W (z, s)) (shiftPoint a W s y)
  set x := p (Pi.single a 1)
  set x' := q (Pi.single a 1)
  have ht : 1 - (τ : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.2 τ.2.2, by linarith [τ.2.1]⟩
  have hx : -1 < x := hW.slope y s
  have hxx : (1 + x) * (1 + x') = 1 := hW.fderiv_shiftBack_axis s y
  have hf := shearFactor_inverse hx ht hxx
  set f := shearFactor x (1 - τ)
  set f' := shearFactor x' (1 - τ)
  have hq : (1 + x) * q u = -p u := DFunLike.congr_fun (hW.fderiv_shiftBack s y) u
  have key : f * p u + f' * q u + f' * x' * (f * p u) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left (by linarith : (1 + x) ≠ 0)
    linear_combination f' * hq + (p u) * hf + f' * f * p u * hxx
  simp only [shearTimes_apply, add_apply, smul_apply, smul_eq_mul, one_apply_eq_self]
  rw [show f * p u + f' * q u + f' * q (Pi.single a 1) * (f * p u) = 0 from key, zero_smul,
    add_zero]

/-- The maps are injective. -/
theorem eq_zero_of_shiftMaps_eq_zero (s : ExtSimplex l) (y : Fin d → ℝ) (τ : unitInterval)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) (h : shiftMaps a W s y τ v = 0) : v = 0 := by
  have h' := DFunLike.congr_fun (hW.shiftMaps_shiftBack_mul s y τ) v
  rw [mul_apply_eq_comp, h, map_zero, one_apply_eq_self] at h'
  exact h'.symm

/-- The maps are invertible. -/
theorem isUnit_shiftMaps (s : ExtSimplex l) (y : Fin d → ℝ) (τ : unitInterval) :
    IsUnit (shiftMaps a W s y τ) := by
  refine ContinuousLinearMap.isUnit_iff_bijective.2 ?_
  have hinj : Function.Injective (shiftMaps a W s y τ) :=
    (injective_iff_map_eq_zero _).2 (hW.eq_zero_of_shiftMaps_eq_zero s y τ)
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- At the stage one the isotopy has the same maps. -/
theorem fderiv_invFun_move (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    fderiv ℝ (hW.move.invFun s 1) v =
      shiftMaps a W s (positionCoords 0 d v).2 0 := by
  let e : EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] (Fin d → ℝ) :=
    (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _).comp (positionCoords 0 d).toContinuousLinearMap
  let i : (Fin d → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
    (positionCoords 0 d).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (Fin 0 → ℝ) _)
  have he : hW.move.invFun s 1 = i ∘ shiftPoint a W s ∘ e := funext (hW.invFun_move s)
  rw [he, (i.hasFDerivAt.comp v ((hW.hasFDerivAt_shiftPoint s (e v)).comp v e.hasFDerivAt)).fderiv,
    shiftMaps_zero]
  refine ContinuousLinearMap.ext fun u ↦ ?_
  ext (j | j)
  · exact j.elim0
  · rfl

end IsShift

end TangleGeneral.Higher
