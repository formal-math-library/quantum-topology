import Canon.Other.Proofs.Knot.Tangle.SlicedRealisation
import Canon.Other.Proofs.Lemmas.Manifold.Round.Ball
import Canon.Other.Proofs.TQFT.Bordism

/-!
# An orthogonal arc in the closed ball

The closed unit ball as a collared domain and as a bordism, and in its plane `y = 0` the arc of
the circle about `(0, 0, 5/3)` of radius `4/3`, which meets the sphere at right angles in
`(∓4/5, 0, 3/5)`, with the band that lies in that plane.
-/

noncomputable section

open Set Metric Module Function
open Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.BallArc

/-- The closed unit ball, collared along the radii. -/
@[reducible]
def domain : CollaredDomain 2 (UnitSphere 2) := roundBall 0 one_pos

theorem val_collar (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    domain.val (domain.collar p) = RadialCollar.halfCollar 0 (-1) 1 p := rfl

theorem val_collar_zero (y : UnitSphere 2) :
    domain.val (domain.collar (y, 0)) = (y : EuclideanSpace ℝ (Fin 3)) := by
  rw [val_collar, RadialCollar.halfCollar, show Prod.map id halfLineCoord
    ((y, 0) : UnitSphere 2 × EuclideanHalfSpace 1) = (y, (0 : ℝ)) from rfl,
    RadialCollar.collarMap_zero, one_smul, zero_add]

open SphereCurves (sphere₂) in
/-- The ball as a bordism from the empty surface to the sphere. -/
@[reducible]
def bordism : Bordism (ClosedOrientedManifold.empty 2) sphere₂ :=
  roundBallBordism 0 one_pos

/-! ### The arc -/

/-- Half the angle of the arc. -/
def halfAngle : ℝ := Real.arcsin (3 / 5)

/-- The angle at a time. -/
def angle (t : ℝ) : ℝ := (2 * t - 1) * halfAngle

/-- The arc. -/
def point (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[4 / 3 * Real.sin (angle t), 0, 5 / 3 - 4 / 3 * Real.cos (angle t)]

/-- The direction of the band, from the arc to the centre of its circle. -/
def normal (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-(4 / 3 * Real.sin (angle t)), 0, 4 / 3 * Real.cos (angle t)]

/-- The velocity of the arc. -/
def tangent (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2 * halfAngle * (4 / 3 * Real.cos (angle t)), 0, 2 * halfAngle * (4 / 3 * Real.sin (angle t))]

theorem halfAngle_pos : 0 < halfAngle :=
  Real.arcsin_pos.2 (by norm_num)

theorem halfAngle_le : halfAngle ≤ Real.pi / 2 :=
  Real.arcsin_le_pi_div_two _

theorem sin_halfAngle : Real.sin halfAngle = 3 / 5 :=
  Real.sin_arcsin (by norm_num) (by norm_num)

theorem cos_halfAngle : Real.cos halfAngle = 4 / 5 := by
  rw [halfAngle, Real.cos_arcsin, show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

theorem abs_angle_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |angle t| ≤ halfAngle := by
  have := halfAngle_pos
  rw [angle, abs_mul, abs_of_pos this]
  exact mul_le_of_le_one_left this.le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

theorem le_cos_angle {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 4 / 5 ≤ Real.cos (angle t) := by
  rw [← cos_halfAngle, ← Real.cos_abs (angle t)]
  exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [halfAngle_le, Real.pi_pos]) (abs_angle_le ht)

theorem injOn_point : InjOn point (Icc 0 1) := fun s hs t ht h ↦ by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  simp [point] at h0
  have hb : ∀ u ∈ Icc (0 : ℝ) 1, angle u ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := fun u hu ↦
    abs_le.1 ((abs_angle_le hu).trans halfAngle_le)
  have := Real.injOn_sin (hb s hs) (hb t ht) h0
  unfold angle at this
  have := mul_right_cancel₀ halfAngle_pos.ne' this
  linarith

theorem point_zero : point 0 = !₂[-4 / 5, 0, 3 / 5] := by
  ext i
  fin_cases i <;> norm_num [point, angle, sin_halfAngle, cos_halfAngle]

theorem point_one : point 1 = !₂[4 / 5, 0, 3 / 5] := by
  ext i
  fin_cases i <;> norm_num [point, angle, sin_halfAngle, cos_halfAngle]

theorem contDiff_point : ContDiff ℝ ∞ point :=
  contDiff_euclidean.2 fun i ↦ by fin_cases i <;> simp [point, angle] <;> fun_prop

theorem norm_point_sq (t : ℝ) :
    point t 0 ^ 2 + point t 2 ^ 2 = 41 / 9 - 40 / 9 * Real.cos (angle t) := by
  simp [point]
  linear_combination (16 / 9) * Real.sin_sq_add_cos_sq (angle t)

theorem norm_point_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖point t‖ ≤ 1 := by
  have h := le_cos_angle ht
  have e : ‖point t‖ ^ 2 = point t 0 ^ 2 + point t 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, point]
  rw [norm_point_sq] at e
  nlinarith [norm_nonneg (point t)]

theorem norm_point_eq_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : ‖point t‖ = 1) :
    t = 0 ∨ t = 1 := by
  have e : ‖point t‖ ^ 2 = point t 0 ^ 2 + point t 2 ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, point]
  rw [norm_point_sq, h] at e
  have hc : Real.cos |angle t| = Real.cos halfAngle := by
    rw [Real.cos_abs, cos_halfAngle]
    linarith
  have hmem : |angle t| ∈ Icc 0 Real.pi :=
    ⟨abs_nonneg _, (abs_angle_le ht).trans (halfAngle_le.trans (by linarith [Real.pi_pos]))⟩
  have := Real.injOn_cos hmem ⟨halfAngle_pos.le, halfAngle_le.trans (by linarith [Real.pi_pos])⟩ hc
  rw [angle, abs_mul, abs_of_pos halfAngle_pos] at this
  rcases abs_eq zero_le_one |>.1 (mul_eq_right₀ halfAngle_pos.ne' |>.1 this) with h' | h'
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)

theorem hasDerivAt_point (t : ℝ) : HasDerivAt point (tangent t) t := by
  have ha : HasDerivAt angle (2 * halfAngle) t :=
    ((((hasDerivAt_id' t).const_mul 2).sub_const 1).mul_const halfAngle).congr_deriv (by simp)
  have e : point = fun t ↦ Real.sin (angle t) • !₂[4 / 3, 0, 0] +
      Real.cos (angle t) • !₂[0, 0, -(4 / 3)] + !₂[0, 0, 5 / 3] :=
    funext fun t ↦ by ext i; fin_cases i <;> simp [point] <;> ring
  rw [e]
  refine (((ha.sin.smul_const _).add (ha.cos.smul_const _)).add_const _).congr_deriv ?_
  ext i
  fin_cases i <;> simp [tangent] <;> ring

/-- The band lies in the plane to the left of the arc. -/
theorem planeFraming_tangent (t : ℝ) : planeFraming (tangent t) = (2 * halfAngle) • normal t := by
  ext i
  fin_cases i <;> simp [planeFraming, tangent, normal]

theorem linearIndependent_tangent_normal (t : ℝ) :
    LinearIndependent ℝ ![tangent t, normal t] := by
  refine LinearIndependent.pair_iff.2 fun a b h ↦ ?_
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
  simp [tangent, normal] at h0 h2
  have hc := Real.sin_sq_add_cos_sq (angle t)
  have ha : a * (2 * halfAngle * (4 / 3)) = 0 := by
    linear_combination Real.cos (angle t) * h0 + Real.sin (angle t) * h2 -
      a * (2 * halfAngle * (4 / 3)) * hc
  have hb : b * (4 / 3) = 0 := by
    linear_combination -Real.sin (angle t) * h0 + Real.cos (angle t) * h2 - b * (4 / 3) * hc
  refine ⟨(mul_eq_zero.1 ha).resolve_right ?_, (mul_eq_zero.1 hb).resolve_right (by norm_num)⟩
  have := halfAngle_pos
  positivity

theorem contDiff_normal : ContDiff ℝ ∞ normal :=
  contDiff_euclidean.2 fun i ↦ by fin_cases i <;> simp [normal, angle] <;> fun_prop

theorem point_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    point t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  mem_closedBall_zero_iff.2 (norm_point_le ht)

/-! ### The band -/

instance : Nonempty (UnitSphere 2) := ⟨RadialCollar.direction 0⟩

/-- The band of the arc: the arc with the field towards the centre of its circle. -/
def band (t : ℝ) : TangentBundle (collarModel 2) domain.Space :=
  domain.lift (point t) (normal t)

theorem val_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : domain.val (band t).proj = point t :=
  domain.val_lift_proj (point_mem ht) _

theorem contMDiffOn_band : ContMDiffOn 𝓘(ℝ) (collarModel 2).tangent ∞ band (Icc 0 1) :=
  domain.contMDiffOn_lift contDiff_point.contDiffOn contDiff_normal.contDiffOn fun _ ↦ point_mem

theorem contMDiffOn_core :
    ContMDiffOn 𝓘(ℝ) (collarModel 2) ∞ (fun t ↦ (band t).proj) (Icc 0 1) :=
  domain.contMDiffOn_retract.comp contDiff_point.contMDiff.contMDiffOn fun _ ↦ point_mem

theorem differential_val_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) domain.val (band t).proj (band t).2 = normal t :=
  domain.differential_val_lift (point_mem ht) _

theorem differential_val_velocity {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    differential (collarModel 2) (𝓡 3) domain.val (band t).proj
      (mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band s).proj) (Icc 0 1) t (1 : ℝ)) =
        tangent t :=
  (domain.differential_val_mfderivWithin contDiff_point.contDiffOn (fun _ ↦ point_mem)
    (uniqueDiffOn_Icc one_pos) ht).trans
    ((hasDerivAt_point t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc one_pos t ht))

theorem injOn_band : InjOn (fun t ↦ (band t).proj) (Icc 0 1) := fun s hs t ht h ↦ by
  refine injOn_point hs ht ?_
  rw [← val_band hs, ← val_band ht]
  exact congrArg domain.val h

theorem linearIndependent_band {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(mfderivWithin 𝓘(ℝ) (collarModel 2) (fun s ↦ (band s).proj) (Icc 0 1) t
      (1 : ℝ) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)), (band t).2] := by
  refine LinearIndependent.pair_iff.2 fun a b hab ↦ ?_
  have h := congrArg (differential (collarModel 2) (𝓡 3) domain.val (band t).proj) hab
  refine LinearIndependent.pair_iff.1 (linearIndependent_tangent_normal t) a b ?_
  rw [← differential_val_velocity ht, ← differential_val_band ht]
  refine Eq.trans ?_ (h.trans (map_zero _))
  erw [map_add, map_smul, map_smul]

end Canon.BallArc
