/-
Tests for the flow box of a planar flow.
-/
import Canon.Published3.Dynamics.PlanarFlowBox
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for `Published3.planarFlowBox`

* Properties: in the flow box the flow is a translation; the velocity of the vector field is the
  derivative in the first coordinate; at a point where the velocity is not zero the flow box is a
  local diffeomorphism at the origin, which preserves the orientation.
* Examples: for the unit translations the flow box is a translate of the identity `(t, s) ↦ t + i s`
  of the plane; for the rotations about the origin it gives polar coordinates.
* Non-example: at a fixed point the flow box is constant.
-/

namespace Published3

namespace PlanarFlowBoxSanity

open Complex Set
open scoped Topology

variable {φ : Flow ℝ ℂ} {p : ℂ} {V : ℂ → ℂ}

/-- The flow box takes the origin to the point. -/
theorem planarFlowBox_zero : planarFlowBox φ p 0 = p := by
  simp [planarFlowBox]

/-- In the flow box the flow is the translation of the first coordinate. -/
theorem flow_planarFlowBox (r t s : ℝ) :
    φ r (planarFlowBox φ p (t, s)) = planarFlowBox φ p (r + t, s) :=
  (φ.map_add r t _).symm

/-- For the flow of a vector field `V` the transversal at `p` is perpendicular to `V p`. -/
theorem planarFlowBox_of_field (h : ∀ z t, HasDerivAt (fun t => φ t z) (V (φ t z)) t) (t s : ℝ) :
    planarFlowBox φ p (t, s) = φ t (p + s * (I * V p)) := by
  have h0 := (h p 0).deriv
  rw [φ.map_zero_apply] at h0
  rw [planarFlowBox, h0]

/-- The flow box takes the first coordinate direction to the vector field. -/
theorem hasDerivAt_planarFlowBox (h : ∀ z t, HasDerivAt (fun t => φ t z) (V (φ t z)) t) (t s : ℝ) :
    HasDerivAt (fun t => planarFlowBox φ p (t, s)) (V (planarFlowBox φ p (t, s))) t :=
  h (p + s * (I * deriv (fun t => φ t p) 0)) t

/-- A flow that is of class `C¹` in time and point together has a flow box of class `C¹`. -/
private theorem contDiff_planarFlowBox (hφ : ContDiff ℝ 1 fun q : ℝ × ℂ => φ q.1 q.2) :
    ContDiff ℝ 1 (planarFlowBox φ p) := by
  have h1 : ContDiff ℝ 1 fun q : ℝ × ℝ => (q.1, p + q.2 * (I * deriv (fun t => φ t p) 0)) :=
    contDiff_fst.prodMk (contDiff_const.add ((ofRealCLM.contDiff.comp contDiff_snd).mul
      contDiff_const))
  exact hφ.comp h1

/-- The derivative of the flow box at the origin takes `(t, s)` to `(t + i s) V p`, so that it
takes the coordinate directions to `V p` and to the perpendicular direction `i V p`. -/
theorem fderiv_planarFlowBox (h : ∀ z t, HasDerivAt (fun t => φ t z) (V (φ t z)) t)
    (hφ : ContDiff ℝ 1 fun q : ℝ × ℂ => φ q.1 q.2) (t s : ℝ) :
    fderiv ℝ (planarFlowBox φ p) 0 (t, s) = (t + s * I) * V p := by
  have hL := ((contDiff_planarFlowBox (p := p) hφ).differentiable one_ne_zero 0).hasFDerivAt
  have h1 : HasDerivAt (fun t => planarFlowBox φ p (t, 0))
      (fderiv ℝ (planarFlowBox φ p) 0 (1, 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hL ((hasDerivAt_id 0).prodMk (hasDerivAt_const 0 0)) rfl
  have h2 : HasDerivAt (fun s => planarFlowBox φ p (0, s))
      (fderiv ℝ (planarFlowBox φ p) 0 (0, 1)) 0 :=
    HasFDerivAt.comp_hasDerivAt_of_eq 0 hL ((hasDerivAt_const 0 0).prodMk (hasDerivAt_id 0)) rfl
  have h3 : HasDerivAt (fun s : ℝ => planarFlowBox φ p (0, s)) (I * V p) 0 := by
    simp only [planarFlowBox_of_field h, φ.map_zero_apply]
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (I * V p)).const_add p
  have h4 := hasDerivAt_planarFlowBox (p := p) h 0 0
  rw [← Prod.zero_eq_mk, planarFlowBox_zero] at h4
  have e : ((t, s) : ℝ × ℝ) = t • ((1, 0) : ℝ × ℝ) + s • ((0, 1) : ℝ × ℝ) := by simp
  rw [e, map_add, map_smul, map_smul, h1.unique h4, h2.unique h3, real_smul, real_smul]
  ring

/-- **Rectification.** For the flow of a vector field `V`, if the flow is of class `C¹` in time and
point together and `V p` is not zero, the flow box is a chart at the origin: it restricts to a
homeomorphism from a neighbourhood of the origin onto a neighbourhood of `p` whose inverse is of
class `C¹`. -/
theorem exists_openPartialHomeomorph (h : ∀ z t, HasDerivAt (fun t => φ t z) (V (φ t z)) t)
    (hφ : ContDiff ℝ 1 fun q : ℝ × ℂ => φ q.1 q.2) (hp : V p ≠ 0) :
    ∃ e : OpenPartialHomeomorph (ℝ × ℝ) ℂ, (0 : ℝ × ℝ) ∈ e.source ∧
      EqOn e (planarFlowBox φ p) e.source ∧ ContDiffAt ℝ 1 e.symm p := by
  have hf := contDiff_planarFlowBox (p := p) hφ
  let M : (ℝ × ℝ) ≃L[ℝ] ℂ := equivRealProdCLM.symm.trans
    ((ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (V p) hp)).restrictScalars ℝ)
  have hM : HasFDerivAt (planarFlowBox φ p) (M : ℝ × ℝ →L[ℝ] ℂ) 0 := by
    refine (hf.differentiable one_ne_zero 0).hasFDerivAt.congr_fderiv ?_
    refine ContinuousLinearMap.ext fun q => (fderiv_planarFlowBox h hφ q.1 q.2).trans ?_
    simp [M, equivRealProdCLM_symm_apply]
  refine ⟨hf.contDiffAt.toOpenPartialHomeomorph _ hM one_ne_zero,
    hf.contDiffAt.mem_toOpenPartialHomeomorph_source hM one_ne_zero, fun q _ => rfl, ?_⟩
  have h2 := hf.contDiffAt.to_localInverse hM one_ne_zero
  rw [planarFlowBox_zero] at h2
  exact h2

/-- The flow of the plane by unit translations along the real axis. -/
def translationFlow : Flow ℝ ℂ where
  toFun t z := z + t
  cont' := by fun_prop
  map_add' s t z := by push_cast; ring
  map_zero' z := by simp

/-- The flow of the plane by rotations about the origin. -/
noncomputable def rotationFlow : Flow ℝ ℂ where
  toFun t z := exp (t * I) * z
  cont' := by fun_prop
  map_add' s t z := by rw [ofReal_add, add_mul, exp_add, mul_assoc]
  map_zero' z := by simp

/-- Example. For the translations the flow box is `(t, s) ↦ p + t + i s`. -/
theorem planarFlowBox_translationFlow (t s : ℝ) :
    planarFlowBox translationFlow p (t, s) = p + t + s * I := by
  rw [planarFlowBox_of_field (V := fun _ => 1) fun z t => ?_]
  · simp [translationFlow]
    ring
  · exact (hasDerivAt_id t).ofReal_comp.const_add z

/-- Example. For the rotations the flow box at `1` is `(t, s) ↦ (1 - s) exp (i t)`: these are polar
coordinates. -/
theorem planarFlowBox_rotationFlow (t s : ℝ) :
    planarFlowBox rotationFlow 1 (t, s) = (1 - s) * exp (t * I) := by
  rw [planarFlowBox_of_field (V := fun z => I * z) fun z t => ?_]
  · simp [rotationFlow]
    ring
  · refine ((((hasDerivAt_id t).ofReal_comp.mul_const I).cexp).mul_const z).congr_deriv ?_
    simp [rotationFlow]
    ring

/-- Non-example. At a fixed point of the flow the flow box is constant, so it is no chart. -/
theorem planarFlowBox_of_fixed (h : ∀ t, φ t p = p) (q : ℝ × ℝ) : planarFlowBox φ p q = p := by
  simp [planarFlowBox, h]

end PlanarFlowBoxSanity

end Published3
