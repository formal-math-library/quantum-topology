import Canon.Other.Proofs.Lemmas.Manifold.Round.Ball
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Plane
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Reflection
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Gluing
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.TraceClosure.BentCylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.BallPoint

/-!
# The ball as half of a cut cylinder of the sphere

With its outgoing collar turned by a positive diffeomorphism `Ω` of the sphere, the closed ball
without its centre is the cylinder of the sphere without the bottom, by the direction turned by `Ω`
and the height of `Canon.ballHeight`; the outgoing collars agree. The chart of space in the ball
carries a point at the distance `q`, where `q² ≥ 1/2`, to the height `q² / (q² + 4)`.

## Main definitions

* `Canon.sphereUpturn`: the quarter turn of the sphere that lifts the second axis to the third.
* `Canon.turnedBall`, `Canon.ballToCylinder`, `Canon.ballChart`.

## Main results

* `Canon.ballToCylinder_outCollar`, `Canon.isLocalDiffeomorphAt_ballToCylinder`
* `Canon.preservesOrientationAt_ballToCylinder`, `Canon.ballToCylinder_ballChart`
-/

noncomputable section

open Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon

open SphereCurves (sphere₂)
open RadialCollar (direction coe_direction)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The domain of the closed unit ball. -/
abbrev unitBallDomain : CollaredDomain 2 (UnitSphere 2) := roundBall 0 one_pos

instance : Nonempty (UnitSphere 2) := ⟨direction 0⟩

private def swapAxes : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)

private def negSecond : E3 ≃ₗᵢ[ℝ] E3 :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ

/-- The quarter turn `(X, Y, Z) ↦ (X, -Z, Y)` of space. -/
def spaceUpturn : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  swapAxes.trans negSecond

lemma spaceUpturn_apply (v : EuclideanSpace ℝ (Fin 3)) : spaceUpturn v = !₂[v 0, -(v 2), v 1] := by
  ext i
  fin_cases i <;> simp [spaceUpturn, swapAxes, negSecond, Equiv.swap_apply_def]

private lemma det_neg_of_matrix {e : E3 ≃ₗᵢ[ℝ] E3}
    (h : (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis e.toLinearEquiv.toLinearMap).det = -1) :
    LinearMap.det e.toLinearEquiv.toLinearMap < 0 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, h]
  norm_num

/-- The quarter turn of the sphere. -/
def sphereUpturn : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2 where
  toFun := sphereIsometryMap spaceUpturn
  invFun := sphereIsometryMap spaceUpturn.symm
  left_inv y := Subtype.ext (spaceUpturn.symm_apply_apply y.1)
  right_inv y := Subtype.ext (spaceUpturn.apply_symm_apply y.1)
  contMDiff_toFun := contMDiff_sphereIsometryMap _
  contMDiff_invFun := contMDiff_sphereIsometryMap _

lemma coe_sphereUpturn (y : UnitSphere 2) :
    (sphereUpturn y : EuclideanSpace ℝ (Fin 3)) = spaceUpturn y := rfl

/-- The quarter turn keeps the orientation of the sphere. -/
theorem isOrientationPreserving_sphereUpturn :
    IsOrientationPreserving (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2)
      sphereUpturn := by
  have hs : LinearMap.det swapAxes.toLinearEquiv.toLinearMap < 0 := det_neg_of_matrix (by
    rw [Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, swapAxes, Equiv.swap_apply_def])
  have hn : LinearMap.det negSecond.toLinearEquiv.toLinearMap < 0 := det_neg_of_matrix (by
    rw [Matrix.det_fin_three]
    simp [LinearMap.toMatrix_apply, negSecond])
  have h : IsOrientationPreserving (ManifoldOrientation.sphere 2) (- -ManifoldOrientation.sphere 2)
      (sphereIsometryMap negSecond ∘ sphereIsometryMap swapAxes) :=
    IsOrientationPreserving.comp
      (isOrientationPreserving_neg_neg_iff.2 (isOrientationReversing_sphereIsometryMap _ hn))
      (isOrientationReversing_sphereIsometryMap _ hs)
      ((contMDiff_sphereIsometryMap _).mdifferentiable (by simp))
      ((contMDiff_sphereIsometryMap _).mdifferentiable (by simp))
  rwa [neg_neg] at h

variable (Ω : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2)

/-- The ball as a filling of the sphere, the boundary read through `Ω`. -/
@[reducible]
def turnedBall (hΩ : IsOrientationPreserving (ManifoldOrientation.sphere 2)
    (ManifoldOrientation.sphere 2) Ω) : Bordism (ClosedOrientedManifold.empty 2) sphere₂ where
  carrier := unitBallDomain.Space
  orientation := unitBallDomain.orientation
  inCollar := isEmptyElim
  outCollar := unitBallDomain.collar ∘ Prod.map Ω.symm id
  isOpenEmbedding_inCollar :=
    ⟨⟨⟨Subsingleton.elim _ _⟩, isEmptyElim⟩, by simp [range_eq_empty]⟩
  isOpenEmbedding_outCollar := unitBallDomain.isOpenEmbedding_collar.comp
    (Ω.symm.toHomeomorph.isOpenEmbedding.prodMap Topology.IsOpenEmbedding.id)
  isLocalDiffeomorph_inCollar := isEmptyElim
  isLocalDiffeomorph_outCollar p :=
    ((Ω.symm.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
      (unitBallDomain.isLocalDiffeomorph_collar _)
  isOrientationPreserving_inCollar := isEmptyElim
  isOrientationReversing_outCollar :=
    (isOrientationReversing_roundBall_collar 0 one_pos).comp
      (hΩ.symm_diffeomorph.prodMap (isOrientationPreserving_id _)
        (Ω.symm.mdifferentiable (by simp)) mdifferentiable_id)
      (unitBallDomain.isLocalDiffeomorph_collar.mdifferentiable (by simp))
      ((Ω.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id)
  disjoint_collars := by simp [range_eq_empty]
  boundary_eq := by
    simp only [eq_empty_of_isEmpty, image_empty, empty_union]
    refine unitBallDomain.boundary_eq.trans ?_
    ext z
    refine ⟨fun ⟨⟨y, t⟩, ht, h⟩ => ⟨(Ω y, t), ht, ?_⟩,
      fun ⟨⟨y, t⟩, ht, h⟩ => ⟨(Ω.symm y, t), ht, h⟩⟩
    simpa using h

/-- The ball over the cylinder of the sphere: the direction turned by `Ω`, and the height. -/
def ballToCylinder (z : unitBallDomain.Space) : UnitSphere 2 × Icc (0 : ℝ) 1 :=
  (Ω (direction (unitBallDomain.val z)),
    projIcc 0 1 zero_le_one (ballHeight ‖unitBallDomain.val z‖))

lemma norm_val_le (z : unitBallDomain.Space) : ‖unitBallDomain.val z‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 (unitBallDomain.val_mem z)

lemma coe_snd_ballToCylinder (z : unitBallDomain.Space) :
    ((ballToCylinder Ω z).2 : ℝ) = ballHeight ‖unitBallDomain.val z‖ :=
  congrArg Subtype.val (projIcc_of_mem (zero_le_one' ℝ) ⟨(ballHeight_pos _).le,
    ballHeight_le_one (norm_nonneg _) (norm_val_le z)⟩)

private lemma radius_eq (s : ℝ) : RadialCollar.radius (-1) 1 s = Real.exp (-collarProfile s / 4) :=
  (one_mul _).trans (by rw [neg_one_mul])

/-- On the outgoing collar the map is the upper collar of the cylinder. -/
theorem ballToCylinder_collar (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    ballToCylinder Ω (unitBallDomain.collar p) =
      cylinderCollarTop (UnitSphere 2) (Ω p.1, p.2) := by
  have hr : 0 < RadialCollar.radius (-1) 1 (halfLineCoord p.2) := RadialCollar.radius_pos one_pos _
  have hv : unitBallDomain.val (unitBallDomain.collar p) =
      RadialCollar.radius (-1) 1 (halfLineCoord p.2) • (p.1 : E3) := by
    show RadialCollar.collarMap 0 (-1) 1 (p.1, halfLineCoord p.2) = _
    rw [RadialCollar.collarMap, zero_add]
  have hn : ‖unitBallDomain.val (unitBallDomain.collar p)‖ =
      RadialCollar.radius (-1) 1 (halfLineCoord p.2) := by
    rw [hv, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
  refine Prod.ext (congrArg Ω (Subtype.ext ?_)) (Subtype.ext ?_)
  · rw [coe_direction (norm_ne_zero_iff.1 (hn.trans_ne hr.ne')), hn, hv, inv_smul_smul₀ hr.ne']
  · rw [coe_snd_ballToCylinder, hn, radius_eq, ballHeight_eq, Real.log_exp]
    · show _ = ((intervalFlip (intervalCollar p.2) : Icc (0 : ℝ) 1) : ℝ)
      rw [coe_intervalFlip_apply, coe_intervalCollar]
      ring
    · rw [Real.log_exp]
      linarith [collarProfile_lt_half (halfLineCoord p.2)]

/-- The outgoing collar of the ball goes onto that of the cylinder. -/
theorem ballToCylinder_outCollar (hΩ : IsOrientationPreserving (ManifoldOrientation.sphere 2)
    (ManifoldOrientation.sphere 2) Ω) (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    ballToCylinder Ω ((turnedBall Ω hΩ).outCollar p) = cylinderCollarTop (UnitSphere 2) p :=
  (ballToCylinder_collar Ω (Ω.symm p.1, p.2)).trans (by rw [Ω.apply_symm_apply])

/-- Off the centre the map is injective. -/
theorem injOn_ballToCylinder :
    InjOn (ballToCylinder Ω) {z | unitBallDomain.val z ≠ 0} := fun z hz w hw h => by
  have hd : direction (unitBallDomain.val z) = direction (unitBallDomain.val w) :=
    Ω.injective (congrArg Prod.fst h)
  have hh := congrArg (fun q : UnitSphere 2 × Icc (0 : ℝ) 1 => (q.2 : ℝ)) h
  simp only [coe_snd_ballToCylinder] at hh
  have hn : ‖unitBallDomain.val z‖ = ‖unitBallDomain.val w‖ := by
    have hl := (strictMono_of_deriv_pos deriv_heightBend_pos).injective hh
    have := congrArg Real.exp
      (show Real.log ‖unitBallDomain.val z‖ = Real.log ‖unitBallDomain.val w‖ by linarith)
    rwa [Real.exp_log (norm_pos_iff.2 hz), Real.exp_log (norm_pos_iff.2 hw)] at this
  refine unitBallDomain.val_injective ?_
  have hd' := congrArg (fun y : UnitSphere 2 => (y : E3)) hd
  simp only [coe_direction hz, coe_direction hw, hn] at hd'
  exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 hw)) hd'

lemma continuousOn_ballToCylinder :
    ContinuousOn (ballToCylinder Ω) {z | unitBallDomain.val z ≠ 0} := by
  refine (Ω.continuous.comp_continuousOn (RadialCollar.contMDiffOn_direction.continuousOn.comp
    unitBallDomain.continuous_val.continuousOn fun z hz => hz)).prodMk ?_
  refine continuous_projIcc.comp_continuousOn (contDiff_heightBend.continuous.comp_continuousOn ?_)
  exact continuousOn_const.add (continuousOn_const.mul
    (unitBallDomain.continuous_val.norm.continuousOn.log fun z hz => norm_ne_zero_iff.2 hz))

private lemma isLocalDiffeomorphAt_height (x : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun y : ℝ => heightBend (1 + 4 * y)) x := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    ((contDiff_heightBend.comp (contDiff_const.add (contDiff_const.mul contDiff_id))
      ).contMDiff.contMDiffOn) (mem_univ x) ?_
  have hd : HasDerivAt (fun y : ℝ => heightBend (1 + 4 * y))
      (4 * deriv heightBend (1 + 4 * x)) x := by
    refine ((contDiff_heightBend.differentiable (by simp) _).hasDerivAt.comp x
      (((hasDerivAt_id' x).const_mul 4).const_add 1)).congr_deriv ?_
    ring
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
  have h0 : 4 * deriv heightBend (1 + 4 * x) ≠ 0 := by linarith [deriv_heightBend_pos (1 + 4 * x)]
  show Bijective fun a : ℝ => a • (4 * deriv heightBend (1 + 4 * x))
  exact ⟨smul_left_injective ℝ h0,
    fun c => ⟨c / (4 * deriv heightBend (1 + 4 * x)), div_mul_cancel₀ _ h0⟩⟩

/-- Off the centre the map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_ballToCylinder {z : unitBallDomain.Space}
    (hz : unitBallDomain.val z ≠ 0) :
    IsLocalDiffeomorphAt (collarModel 2) ((𝓡 2).prod (𝓡∂ 1)) ∞ (ballToCylinder Ω) z := by
  by_cases hb : z ∈ unitBallDomain.collar '' {p | p.2 = 0}
  · obtain ⟨p, -, rfl⟩ := hb
    refine (unitBallDomain.isLocalDiffeomorph_collar p).of_comp_right ?_
    refine (((Ω.isLocalDiffeomorph p.1).prodMap
      ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
        (isLocalDiffeomorph_cylinderCollarTop _)).congr_of_eventuallyEq
          (.of_forall fun q => ballToCylinder_collar Ω q)
  have hlt : ‖unitBallDomain.val z‖ < 1 := (norm_val_le z).lt_of_ne fun h => hb <| by
    refine (unitBallDomain.val_mem_image_zero_iff).1 ?_
    show unitBallDomain.val z ∈ RadialCollar.collarMap (0 : E3) (-1) 1 '' {p | p.2 = 0}
    rw [RadialCollar.image_zero one_pos (by norm_num)]
    simpa using h
  have hz1 : 1 + 4 * Real.log ‖unitBallDomain.val z‖ < 1 := by
    linarith [Real.log_neg (norm_pos_iff.2 hz) hlt]
  have hin : ((ballToCylinder Ω z).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    rw [coe_snd_ballToCylinder]
    refine ⟨ballHeight_pos _, ?_⟩
    calc ballHeight ‖unitBallDomain.val z‖ < heightBend 1 :=
          (strictMono_of_deriv_pos deriv_heightBend_pos) hz1
      _ = 1 := heightBend_eq (by norm_num)
  have hg := ((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph
    (ballToCylinder Ω z).1).prodMap (isLocalDiffeomorphAt_intervalVal hin)
  have hcomp := ((unitBallDomain.isLocalDiffeomorphAt_val hb).comp _ _
    (Neck.isLocalDiffeomorphAt_polarCoord hz)).comp _ _
      ((Ω.isLocalDiffeomorph _).prodMap (isLocalDiffeomorphAt_height _))
  refine IsLocalDiffeomorphAt.of_comp (g := ballToCylinder Ω) (z := z) hg ?_
    (hcomp.congr_of_eventuallyEq (.of_forall fun w => ?_))
  · exact ((continuousOn_ballToCylinder Ω).continuousAt
      ((isOpen_compl_singleton.preimage unitBallDomain.continuous_val).mem_nhds hz))
  · exact Prod.ext rfl (coe_snd_ballToCylinder Ω w)

/-- Off the centre the map keeps orientations. -/
theorem preservesOrientationAt_ballToCylinder (hΩ : IsOrientationPreserving
    (ManifoldOrientation.sphere 2) (ManifoldOrientation.sphere 2) Ω) {z : unitBallDomain.Space}
    (hz : unitBallDomain.val z ≠ 0) :
    PreservesOrientationAt unitBallDomain.orientation sphere₂.cylinderOrientation
      (ballToCylinder Ω) z := by
  have : PreconnectedSpace (UnitSphere 2) := SpherePlane.connectedSpace.toPreconnectedSpace
  have hpre : IsPreconnected {w : unitBallDomain.Space | unitBallDomain.val w ≠ 0} := by
    have he : {w : unitBallDomain.Space | unitBallDomain.val w ≠ 0} =
        (fun q : UnitSphere 2 × ℝ => unitBallDomain.retract (q.2 • (q.1 : E3))) ''
          (univ ×ˢ Ioc 0 1) := by
      ext w
      refine ⟨fun hw => ⟨(direction (unitBallDomain.val w), ‖unitBallDomain.val w‖),
        ⟨mem_univ _, norm_pos_iff.2 hw, norm_val_le w⟩, ?_⟩, ?_⟩
      · show unitBallDomain.retract (‖unitBallDomain.val w‖ • _) = w
        rw [coe_direction hw, smul_inv_smul₀ (norm_ne_zero_iff.2 hw),
          unitBallDomain.retract_val]
      · rintro ⟨⟨y, ρ⟩, ⟨-, h0, h1⟩, rfl⟩
        show unitBallDomain.val (unitBallDomain.retract (ρ • (y : E3))) ≠ 0
        rw [unitBallDomain.val_retract (mem_closedBall_zero_iff.2 (by
          rwa [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h0.le]))]
        exact smul_ne_zero h0.ne' (ne_zero_of_mem_unit_sphere y)
    rw [he]
    refine (isPreconnected_univ.prod isPreconnected_Ioc).image _ ?_
    refine unitBallDomain.contMDiffOn_retract.continuousOn.comp
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst)).continuousOn
      fun q hq => mem_closedBall_zero_iff.2 ?_
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hq.2.1.le]
    exact hq.2.2
  set p : UnitSphere 2 × EuclideanHalfSpace 1 := (direction 0, 0)
  have hp : unitBallDomain.val (unitBallDomain.collar p) ≠ 0 := by
    rw [val_roundBall_collar_zero, zero_add, one_smul]
    exact ne_zero_of_mem_unit_sphere _
  refine PreservesOrientationAt.of_isPreconnected hpre
    (fun w hw => (isLocalDiffeomorphAt_ballToCylinder Ω hw).contMDiffAt.of_le (by simp))
    (fun w hw => bijective_differential (isLocalDiffeomorphAt_ballToCylinder Ω hw) (by simp))
    (x := unitBallDomain.collar p) hp ?_ hz
  have hcomp : PreservesOrientationAt
      ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.halfSpace 1))
      (-sphere₂.cylinderOrientation) (ballToCylinder Ω ∘ unitBallDomain.collar) p :=
    PreservesOrientationAt.congr (((Bordism.isOrientationReversing_cylinderCollarTop sphere₂).comp
      (hΩ.prodMap (isOrientationPreserving_id _) (Ω.mdifferentiable (by simp)) mdifferentiable_id)
      (isLocalDiffeomorph_cylinderCollarTop.mdifferentiable (by simp))
      ((Ω.mdifferentiable (by simp)).prodMap mdifferentiable_id)) p)
        (.of_forall fun q => ballToCylinder_collar Ω q)
  have h := PreservesOrientationAt.of_comp_right (o' := -unitBallDomain.orientation)
    (isOrientationReversing_roundBall_collar 0 one_pos p) hcomp
    ((isLocalDiffeomorphAt_ballToCylinder Ω hp).mdifferentiableAt (by simp))
    ((unitBallDomain.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))
  exact preservesOrientationAt_neg_neg_iff.1 h

/-- The chart of space in the ball. -/
def ballChart (v : EuclideanSpace ℝ (Fin 3)) : unitBallDomain.Space :=
  unitBallDomain.retract (ballPoint v)

lemma val_ballChart (v : EuclideanSpace ℝ (Fin 3)) :
    unitBallDomain.val (ballChart v) = ballPoint v :=
  unitBallDomain.val_retract (mem_closedBall_zero_iff.2 (norm_ballPoint_lt v).le)

/-- The chart is a positive embedding. -/
theorem isPositiveEmbedding_ballChart :
    Skein.IsPositiveEmbedding unitBallDomain.orientation ballChart := by
  have hsm : ContMDiff (𝓡 3) (collarModel 2) ∞ ballChart :=
    contMDiffOn_univ.1 (unitBallDomain.contMDiffOn_retract.comp
      contDiff_ballPoint.contMDiff.contMDiffOn fun v _ =>
        mem_closedBall_zero_iff.2 (norm_ballPoint_lt v).le)
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving hsm (fun v w h => ?_) fun v => ?_
  · refine injective_ballPoint ?_
    rw [← val_ballChart, ← val_ballChart, h]
  · refine PreservesOrientationAt.of_comp_left (unitBallDomain.isOrientationPreserving_val _)
      (PreservesOrientationAt.congr (isPositiveEmbedding_ballPoint.isOrientationPreserving v)
        (.of_forall val_ballChart)) ?_ ((hsm v).mdifferentiableAt (by simp))
    exact (unitBallDomain.contMDiff_val _).mdifferentiableAt (by simp)

/-- The chart read over the cylinder. -/
theorem ballToCylinder_ballChart {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 / 2 ≤ ‖v‖ ^ 2) :
    (ballToCylinder Ω (ballChart v)).1 = Ω (direction v) ∧
      ((ballToCylinder Ω (ballChart v)).2 : ℝ) = ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4) := by
  have h0 : v ≠ 0 := by
    rintro rfl
    norm_num at hv
  have hc := ballFactor_pos (sq_nonneg ‖v‖)
  have hv0 : ballPoint v ≠ 0 := smul_ne_zero hc.ne' h0
  refine ⟨congrArg Ω (Subtype.ext ?_), ?_⟩
  · rw [val_ballChart, coe_direction hv0, coe_direction h0, norm_ballPoint, ballPoint, smul_smul,
      mul_inv, mul_comm (ballFactor _)⁻¹, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]
  · rw [coe_snd_ballToCylinder, val_ballChart, ballHeight_norm_ballPoint hv]

end Canon

end
