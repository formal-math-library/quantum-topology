/-
The unit circle as the boundary of the disc.
-/
import Canon.Manifold.Models.ClosedBallFrame
import Canon.Manifold.Models.ClosedBallOutward
import Canon.Manifold.Models.ClosedBallRoundCircle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The boundary of the disc

The anticlockwise unit circle runs once round the boundary of the disc in the direction of the
boundary orientation. The radius to the point `(1, 0)` meets it at its end.

## Main results

* `Surface.StandardGeneratorsSanity.unitCircle_spec`: the direction of the unit circle.
-/

namespace Surface.StandardGeneratorsSanity

open Manifold Module
open scoped Manifold ContDiff

noncomputable section

/-- The point `(cos 2πt, sin 2πt)`. -/
def circlePoint (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Manifold.ClosedBall.planeEquiv (Circle.exp (2 * Real.pi * t) : ℂ)

theorem norm_circlePoint (t : ℝ) : ‖circlePoint t‖ = 1 := by
  rw [circlePoint, LinearIsometryEquiv.norm_map, Circle.norm_coe]

/-- The anticlockwise unit circle in the disc. -/
def unitCircle (t : ℝ) : Manifold.ClosedBall 2 :=
  ClosedBall.mk (circlePoint t) (norm_circlePoint t).le

theorem circlePoint_apply (t : ℝ) :
    circlePoint t 0 = Real.cos (2 * Real.pi * t) ∧
      circlePoint t 1 = Real.sin (2 * Real.pi * t) := by
  simp [circlePoint, ClosedBall.planeEquiv, Complex.exp_re, Complex.exp_im]

theorem hasDerivAt_circlePoint (t : ℝ) : HasDerivAt circlePoint
    ((WithLp.toLp 2 ![-(2 * Real.pi * Real.sin (2 * Real.pi * t)),
      2 * Real.pi * Real.cos (2 * Real.pi * t)] : EuclideanSpace ℝ (Fin 2))) t := by
  have h : circlePoint = fun s : ℝ =>
      (WithLp.toLp 2 ![Real.cos (2 * Real.pi * s), Real.sin (2 * Real.pi * s)] :
        EuclideanSpace ℝ (Fin 2)) := funext fun s => by
    ext i
    fin_cases i
    · exact (circlePoint_apply s).1
    · exact (circlePoint_apply s).2
  rw [h]
  refine ((EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt
    t (hasDerivAt_pi.2 fun i => ?_)
  have hl : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  fin_cases i
  · simpa [mul_comm] using hl.cos
  · simpa [mul_comm] using hl.sin

theorem contDiff_circlePoint : ContDiff ℝ ∞ circlePoint :=
  Manifold.ClosedBall.planeEquiv.toContinuousLinearEquiv.contDiff.comp
    (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)).mul contDiff_const))

theorem contMDiff_unitCircle : ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ unitCircle :=
  ClosedBall.contMDiff_mk (m := ⊤) contDiff_circlePoint.contMDiff
    fun t => (norm_circlePoint t).le

/-- The velocity of the circle, seen in the plane. -/
theorem mvfderiv_velocity (t : ℝ) :
    mvfderiv (𝓡∂ 2) (ClosedBall.val : Manifold.ClosedBall 2 → EuclideanSpace ℝ (Fin 2))
        (unitCircle t) (mfderiv 𝓘(ℝ) (𝓡∂ 2) unitCircle t (1 : ℝ)) =
      WithLp.toLp 2 ![-(2 * Real.pi * Real.sin (2 * Real.pi * t)),
        2 * Real.pi * Real.cos (2 * Real.pi * t)] := by
  have h := mfderiv_comp_apply (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))) t
    (g := (ClosedBall.val : Manifold.ClosedBall 2 → EuclideanSpace ℝ (Fin 2))) (f := unitCircle)
    ((ClosedBall.contMDiff_val _).mdifferentiableAt (by simp))
    ((contMDiff_unitCircle t).mdifferentiableAt (by simp)) (1 : ℝ)
  refine Eq.trans (h.symm : _) ?_
  rw [show (ClosedBall.val ∘ unitCircle) = circlePoint from rfl, mfderiv_eq_fderiv]
  exact (hasDerivAt_circlePoint t).hasFDerivAt.fderiv ▸ one_smul ℝ _

theorem range_unitCircle : Set.range unitCircle = (𝓡∂ 2).boundary (Manifold.ClosedBall 2) := by
  rw [ClosedBall.boundary_eq]
  ext p
  refine ⟨?_, fun hp => ?_⟩
  · rintro ⟨t, rfl⟩
    exact norm_circlePoint t
  · obtain ⟨z, hz⟩ := ClosedBall.exists_roundCircle_one_eq p hp
    obtain ⟨s, hs⟩ : ∃ s : ℝ, Circle.exp s = z := ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩
    refine ⟨s / (2 * Real.pi), ClosedBall.ext ?_⟩
    rw [← hz, ClosedBall.val_roundCircle, one_smul, ← hs]
    show circlePoint _ = _
    rw [circlePoint, mul_div_cancel₀ _ (by positivity)]

/-- The determinant of two vectors of the plane. -/
theorem det_two (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det v = v 0 0 * v 1 1 - v 1 0 * v 0 1 := by
  rw [Basis.det_apply, Matrix.det_fin_two]
  rfl

/-- The anticlockwise unit circle runs once round the boundary of the disc, and an outward vector
followed by its velocity is a positive basis. -/
theorem unitCircle_spec :
    ContMDiff 𝓘(ℝ) (𝓡∂ 2) ∞ unitCircle ∧ Function.Periodic unitCircle 1 ∧
      Set.InjOn unitCircle (Set.Ico 0 1) ∧ unitCircle 0 ∈ (𝓡∂ 2).boundary (Manifold.ClosedBall 2) ∧
      Set.range unitCircle =
        connectedComponentIn ((𝓡∂ 2).boundary (Manifold.ClosedBall 2)) (unitCircle 0) ∧
      ∀ t : ℝ, ∃ e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
          (TangentSpace (𝓡∂ 2) (unitCircle t)),
        Manifold.IsOutwardPointing (𝓡∂ 2) (unitCircle t) (e ⟨0, by simp⟩) ∧
          e ⟨1, by simp⟩ = mfderiv 𝓘(ℝ) (𝓡∂ 2) unitCircle t (1 : ℝ) ∧
          e.orientation = (ClosedBall.orientation 2).toFun (unitCircle t) := by
  refine ⟨contMDiff_unitCircle, fun t => ClosedBall.ext ?_, fun s hs t ht h => ?_, ?_, ?_, ?_⟩
  · show circlePoint (t + 1) = circlePoint t
    rw [circlePoint, circlePoint, mul_add, mul_one, Circle.exp_add_two_pi]
  · have h' : Circle.exp (2 * Real.pi * s) = Circle.exp (2 * Real.pi * t) :=
      Subtype.ext (ClosedBall.planeEquiv.injective (congrArg ClosedBall.val h))
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h'
    have hst : s = t + m := by
      field_simp at hm
      nlinarith [Real.pi_pos]
    have hm0 : (m : ℝ) < 1 ∧ -1 < (m : ℝ) := ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    have h1 : m < 1 := by exact_mod_cast hm0.1
    have h2 : -1 < m := by exact_mod_cast hm0.2
    simpa [show m = 0 by omega] using hst
  · exact range_unitCircle ▸ Set.mem_range_self 0
  · rw [← range_unitCircle]
    exact ((isPreconnected_range contMDiff_unitCircle.continuous).connectedComponentIn
      (Set.mem_range_self 0)).symm
  · intro t
    set v : Fin 2 → TangentSpace (𝓡∂ 2) (unitCircle t) :=
      ![ClosedBall.outward (unitCircle t), mfderiv 𝓘(ℝ) (𝓡∂ 2) unitCircle t (1 : ℝ)] with hv
    have hdet : (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.det (fun i =>
        mvfderiv (𝓡∂ 2) (ClosedBall.val : Manifold.ClosedBall 2 → EuclideanSpace ℝ (Fin 2))
          (unitCircle t) (v i)) = 2 * Real.pi := by
      rw [det_two]
      simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, mvfderiv_velocity,
        ClosedBall.mvfderiv_val_outward]
      show circlePoint t 0 * (2 * Real.pi * Real.cos (2 * Real.pi * t)) -
        -(2 * Real.pi * Real.sin (2 * Real.pi * t)) * circlePoint t 1 = _
      rw [(circlePoint_apply t).1, (circlePoint_apply t).2]
      linear_combination (2 * Real.pi) * Real.cos_sq_add_sin_sq (2 * Real.pi * t)
    have hli : LinearIndependent ℝ v := LinearIndependent.of_comp
      (mvfderiv (𝓡∂ 2) (ClosedBall.val : Manifold.ClosedBall 2 → EuclideanSpace ℝ (Fin 2))
          (unitCircle t)).toLinearMap
      ((Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).2
        (isUnit_iff_ne_zero.2 fun h =>
          (by positivity : (2 * Real.pi : ℝ) ≠ 0) (hdet.symm.trans h))).1
    obtain ⟨bv, hbv⟩ : ∃ bv : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) (unitCircle t)), ⇑bv = v :=
      ⟨basisOfLinearIndependentOfCardEqFinrank hli
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm,
        coe_basisOfLinearIndependentOfCardEqFinrank _ _⟩
    refine ⟨bv.reindex (finCongr finrank_euclideanSpace_fin.symm), ?_, ?_, ?_⟩
    · rw [Basis.reindex_apply, hbv]
      exact ClosedBall.isOutwardPointing_outward (norm_circlePoint t)
    · rw [Basis.reindex_apply, hbv]
      rfl
    · rw [ClosedBall.orientation_eq_iff_det_pos]
      simp only [Basis.reindex_apply, Equiv.symm_apply_apply]
      rw [hbv, hdet]
      positivity

/-- The loop once round the boundary of the disc. -/
def unitLoop : Path (unitCircle 0) (unitCircle 0) where
  toFun t := unitCircle t
  continuous_toFun := contMDiff_unitCircle.continuous.comp continuous_subtype_val
  source' := rfl
  target' := by simpa using unitCircle_spec.2.1 0

/-- The centre of the disc. -/
def discCentre : Manifold.ClosedBall 2 := ClosedBall.mk 0 (by simp)

/-- The radius from the centre of the disc to the point `(1, 0)`. -/
def discRadius : Path discCentre (unitCircle 0) where
  toFun t := ClosedBall.mk ((t : ℝ) • circlePoint 0) (by
    rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg t.2.1]
    exact t.2.2)
  continuous_toFun := ClosedBall.isEmbedding_val.continuous_iff.2
    (continuous_subtype_val.smul continuous_const)
  source' := ClosedBall.ext (zero_smul ℝ _)
  target' := ClosedBall.ext (one_smul ℝ _)

theorem norm_discRadius (t : unitInterval) : ‖(discRadius t).val‖ = t := by
  show ‖(t : ℝ) • circlePoint 0‖ = t
  rw [norm_smul, norm_circlePoint, mul_one, Real.norm_of_nonneg t.2.1]

end

end Surface.StandardGeneratorsSanity
