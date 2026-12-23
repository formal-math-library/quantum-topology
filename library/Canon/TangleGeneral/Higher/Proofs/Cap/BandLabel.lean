import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth
import Canon.TangleGeneral.Higher.Proofs.Members.Frame
import Canon.TangleGeneral.Slices.Proofs.Slice

/-!
# The labels of the boundary spheres of caps

A path of frames carries a bowl over the plane of its start, whose part at height two is a sphere
in that plane, parametrised by the unit sphere.  The framing of the bowl at a point of this
sphere is the path of frames sheared by the slope, and starts at a plane without the vertical
vector.  So it gives a label of slices, continuous in the path and the point.

## Main definitions

* `TangleGeneral.Higher.levelPoint`, `levelDirection`: the sphere at height two and its
  parameters.
* `TangleGeneral.Higher.levelTurn`: the sheared frames.
* `TangleGeneral.Higher.capBandLabel`: the labels of the boundary spheres.

## Main results

* `TangleGeneral.Higher.levelPoint_levelDirection`: the parameters of the sphere at height two.
-/

open HigherBord HigherTangle ContinuousLinearMap
open TangleGeneral.Slices (RegularPaths inclTime sliceLabel range_inclTime norm_lastVec
  SlicedLabel labelPlane)
open scoped unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- The parameters of a boundary sphere. -/
abbrev CapSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The coordinates of a parameter. -/
def sphereCoords : C(CapSphere n, Fin (n + 1) → ℝ) :=
  ⟨fun w i ↦ w.1 i, continuous_pi fun i ↦
    (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).comp continuous_subtype_val⟩

/-- The starting frame of a path of frames is injective. -/
theorem injective_startDir (f : CapFrames k n) : Function.Injective (startDir f) :=
  injective_of_horizontalIncl (by rw [horizontalIncl_comp_startDir]; exact f.2.1 0)

/-- The coordinates of a parameter do not vanish. -/
theorem sphereCoords_ne_zero (w : CapSphere n) : sphereCoords w ≠ 0 := fun e ↦ by
  have h : (w.1 : EuclideanSpace ℝ (Fin (n + 1))) = 0 := PiLp.ext fun i ↦ congrFun e i
  exact Metric.ne_of_mem_sphere w.2 one_ne_zero h

/-- The squared length of the image of a parameter in the plane. -/
def startSq (p : CapFrames k n × CapSphere n) : ℝ :=
  ∑ i, startDir p.1 (sphereCoords p.2) i ^ 2

/-- It is positive. -/
theorem startSq_pos (p : CapFrames k n × CapSphere n) : 0 < startSq p := by
  refine (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).lt_of_ne fun e ↦ ?_
  have h : startDir p.1 (sphereCoords p.2) = startDir p.1 0 := funext fun i ↦ by
    rw [map_zero]
    simpa using (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _).1 e.symm i
      (Finset.mem_univ i)
  exact sphereCoords_ne_zero _ (injective_startDir p.1 h)

/-- The squared length is continuous. -/
theorem continuous_startSq : Continuous (startSq (k := k) (n := n)) :=
  continuous_finsetSum _ fun i _ ↦ (((continuous_apply i).comp
    ((startDir.continuous.comp continuous_fst).clm_apply
      (sphereCoords.continuous.comp continuous_snd))).pow 2)

/-- **The point of the plane at height two** in a direction. -/
def levelPoint : C(CapFrames k n × CapSphere n, Fin (n + 1) → ℝ) :=
  ⟨fun p ↦ (Real.sqrt (2 * startSq p))⁻¹ • sphereCoords p.2,
    ((Real.continuous_sqrt.comp (continuous_const.mul continuous_startSq)).inv₀ fun p ↦
      (Real.sqrt_pos.2 (mul_pos two_pos (startSq_pos p))).ne').smul
        (sphereCoords.continuous.comp continuous_snd)⟩

/-- It is at height two. -/
theorem sum_sq_startDir_levelPoint (p : CapFrames k n × CapSphere n) :
    4 * ∑ i, startDir p.1 (levelPoint p) i ^ 2 = 2 := by
  have h := startSq_pos p
  simp only [levelPoint, ContinuousMap.coe_mk, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow,
    ← Finset.mul_sum]
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  change 4 * ((2 * startSq p)⁻¹ * startSq p) = 2
  field_simp
  norm_num

/-- The slope of a bowl over a frame at a point of the plane. -/
def bowlSlope (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (τ : Fin (n + 1) → ℝ) :
    (Fin (n + 1) → ℝ) →L[ℝ] ℝ :=
  (8 : ℝ) • ∑ i, D τ i • (ContinuousLinearMap.proj i).comp D

/-- Its values. -/
theorem bowlSlope_apply (D : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (τ v : Fin (n + 1) → ℝ) : bowlSlope D τ v = 8 * ∑ i, D τ i * D v i := by
  simp [bowlSlope]

/-- **The frames of a bowl at a point of the plane**: the path of frames sheared by the slope. -/
def levelTurn (f : CapFrames k n) (τ : Fin (n + 1) → ℝ) (t : I) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  f.1 t + ((1 - (t : ℝ)) • (bowlSlope (startDir f) τ).comp
    ((leftInverse (startDir f)).comp ((horizontal k n).comp (f.1 t)))).smulRight (lastUnit k n)

/-- They are injective. -/
theorem injective_levelTurn (f : CapFrames k n) (τ : Fin (n + 1) → ℝ) (t : I) :
    Function.Injective (levelTurn f τ t) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have h : horizontal k n (f.1 t v) = 0 := by
    simpa [levelTurn] using congrArg (horizontal k n) hv
  refine (injective_iff_map_eq_zero _).1 (f.2.1 t) v ?_
  simpa [levelTurn, h] using hv

/-- They move continuously. -/
theorem continuous_levelTurn : Continuous fun q : (CapFrames k n × (Fin (n + 1) → ℝ)) × I ↦
    levelTurn q.1.1 q.1.2 q.2 := by
  have hf : Continuous fun q : (CapFrames k n × (Fin (n + 1) → ℝ)) × I ↦ q.1.1.1 q.2 :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).eval continuous_snd
  have hD : Continuous fun q : (CapFrames k n × (Fin (n + 1) → ℝ)) × I ↦ startDir q.1.1 :=
    startDir.continuous.comp (continuous_fst.comp continuous_fst)
  have hL : Continuous fun q : (CapFrames k n × (Fin (n + 1) → ℝ)) × I ↦
      leftInverse (startDir q.1.1) :=
    continuous_iff_continuousAt.2 fun q ↦ ContinuousAt.comp (g := leftInverse)
      (f := fun q : (CapFrames k n × (Fin (n + 1) → ℝ)) × I ↦ startDir q.1.1)
      (continuousAt_leftInverse (injective_startDir _)) hD.continuousAt
  have hs : Continuous fun q : (CapFrames k n × (Fin (n + 1) → ℝ)) × I ↦
      bowlSlope (startDir q.1.1) q.1.2 :=
    (continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp
      (hD.clm_apply (continuous_snd.comp continuous_fst))).smul
        (continuous_const.clm_comp hD)).const_smul (8 : ℝ)
  refine hf.add ((Continuous.clm_apply ((ContinuousLinearMap.smulRightL ℝ (Fin (n + 1) → ℝ)
    (Fin (k + (n + 1)) → ℝ)).continuous.comp ?_) continuous_const).congr fun _ ↦ rfl)
  exact (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
    (hs.clm_comp (hL.clm_comp (continuous_const.clm_comp hf)))

/-- At the start the last coordinate of the image of the point is the slope along it. -/
theorem levelTurn_zero_last (f : CapFrames k n) (τ : Fin (n + 1) → ℝ) :
    levelTurn f τ 0 τ (Fin.last (k + n)) = 8 * ∑ i, startDir f τ i ^ 2 := by
  have e : horizontal k n (f.1 0 τ) = startDir f τ := rfl
  have h₀ : f.1 0 τ (Fin.last (k + n)) = 0 := f.2.2.1 τ
  simp [levelTurn, e, h₀, leftInverse_apply (injective_startDir f), bowlSlope_apply, lastUnit, sq]

/-- The planes orthogonal to the frames along the sphere at height two. -/
def levelPlanes : C((CapFrames k n × CapSphere n) × I, Continuous.Plane k (n + 1)) :=
  ⟨fun q ↦ normalPlaneOf (injective_levelTurn q.1.1 (levelPoint q.1) q.2),
    continuous_normalPlaneOf (continuous_levelTurn.comp
      (((continuous_fst.comp continuous_fst).prodMk
        (levelPoint.continuous.comp continuous_fst)).prodMk continuous_snd))
      fun q ↦ injective_levelTurn q.1.1 (levelPoint q.1) q.2⟩

/-- They start at planes without the vertical vector. -/
theorem levelPlanes_zero_apply_ne (p : CapFrames k n × CapSphere n) :
    (levelPlanes (p, 0)).1 (Slices.lastVec 0 (k + n)) ≠ Slices.lastVec 0 (k + n) := fun hfix ↦ by
  have hmem : Slices.lastVec 0 (k + n) ∈ (levelPlanes (p, 0)).toSubmodule := ⟨_, hfix⟩
  rw [show levelPlanes (p, 0) = normalPlaneOf (injective_levelTurn p.1 (levelPoint p) 0) from rfl,
    toSubmodule_normalPlaneOf] at hmem
  have h := (Submodule.mem_orthogonal _ _).1 hmem
    (euclidVectorL _ (levelTurn p.1 (levelPoint p) 0 (levelPoint p))) ⟨levelPoint p, rfl⟩
  rw [real_inner_comm, Slices.inner_lastVec] at h
  have h' : levelTurn p.1 (levelPoint p) 0 (levelPoint p) (Fin.last (k + n)) = 0 := h
  rw [levelTurn_zero_last] at h'
  linarith [sum_sq_startDir_levelPoint p]

/-- They end at the base plane. -/
theorem levelPlanes_one (p : CapFrames k n × CapSphere n) :
    levelPlanes (p, 1) = basePoint 0 k (n + 1) :=
  normalPlaneOf_lastFrame (injective_levelTurn p.1 (levelPoint p) 1)
    (by simp [levelTurn, p.1.2.2.2])

/-- **The framing paths along the spheres at height two.** -/
def bandRegularPath :
    C(CapFrames k n × CapSphere n,
      RegularPaths (Slices.lastVec 0 (k + n)) (basePoint 0 k (n + 1))) :=
  ⟨fun p ↦ ⟨(⟨levelPlanes (p, 0), levelPlanes_zero_apply_ne p⟩, levelPlanes.curry p), rfl,
      levelPlanes_one p⟩,
    (((levelPlanes.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _).prodMk
      levelPlanes.curry.continuous).subtype_mk _⟩

/-- **The labels of the boundary spheres of caps.** -/
def capBandLabel : C(CapFrames k n × CapSphere n, SlicedLabel 0 k n) :=
  (sliceLabel (range_inclTime 0 (k + n)) (norm_lastVec 0 (k + n))).comp bandRegularPath

/-- The planes along the boundary spheres. -/
abbrev capBandPlanes :
    C(CapFrames k n × CapSphere n,
      RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))) :=
  (labelPlane 0 k n).comp capBandLabel

/-- The direction of a nonzero point of the plane. -/
def levelDirection (τ : Fin (n + 1) → ℝ) (h : τ ≠ 0) : CapSphere n :=
  ⟨‖WithLp.toLp 2 τ‖⁻¹ • WithLp.toLp 2 τ, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact fun e ↦ h (funext fun i ↦ congrArg (fun v ↦ v i) (norm_eq_zero.1 e) :)⟩

/-- **The points at height two are given by their directions.** -/
theorem levelPoint_levelDirection (f : CapFrames k n) (τ : Fin (n + 1) → ℝ) (h : τ ≠ 0)
    (hτ : 4 * ∑ i, startDir f τ i ^ 2 = 2) : levelPoint (f, levelDirection τ h) = τ := by
  have hc : sphereCoords (levelDirection τ h) = ‖WithLp.toLp 2 τ‖⁻¹ • τ := rfl
  have hpos : 0 < ‖WithLp.toLp 2 τ‖ :=
    norm_pos_iff.2 fun e ↦ h (funext fun i ↦ congrArg (fun v ↦ v i) e :)
  have hs : startSq (f, levelDirection τ h) = (‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ * (1 / 2) := by
    simp only [startSq, hc, map_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
      inv_pow]
    congr 1
    linarith
  show (Real.sqrt (2 * startSq (f, levelDirection τ h)))⁻¹ • sphereCoords (levelDirection τ h) = τ
  rw [hs, hc, show 2 * ((‖WithLp.toLp 2 τ‖ ^ 2)⁻¹ * (1 / 2)) = (‖WithLp.toLp 2 τ‖⁻¹) ^ 2 by
    rw [inv_pow]; ring, Real.sqrt_sq (inv_nonneg.2 hpos.le), inv_inv, smul_smul,
    mul_inv_cancel₀ hpos.ne', one_smul]

end TangleGeneral.Higher
