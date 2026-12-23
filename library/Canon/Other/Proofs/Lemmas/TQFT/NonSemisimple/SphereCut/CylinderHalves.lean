import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedReverse
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Compress.TubeCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CylinderPicture
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SumThroughEmpty

/-!
# The two halves of the cylinder of a row

Outside the image of the unit ball of space the map of the coupon ball onto the cylinder of the row
is onto the part above the height one fifth, the outgoing collar lying above one half. So the
collar of the coupon ball is adapted, and with the ball read backwards it makes a cobordism of the
sphere of the row to itself that factors through the empty surface.

## Main definitions

* `Canon.SphereRow.IsRayShift.couponTest`: the coupon ball read backwards.
* `Canon.SphereRow.IsRayShift.cutCylinder`: the test followed by the coupon ball.

## Main results

* `Canon.CouponBall.notMem_image_ballChart_iff`
* `Canon.SphereRow.IsRayShift.hasAdaptedCollar_cutCylinder`,
  `Canon.SphereRow.IsRayShift.hasAdaptedInCollar_cutCylinder`
-/

noncomputable section

open CategoryTheory Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff

namespace Canon

open SphereCurves (sphere₂)
open RadialCollar (direction coe_direction)
open CouponBall (legPoint legBand couponSquare bandTime)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CouponBall

/-- Off the image of the unit ball of space the height is over one fifth. -/
theorem notMem_image_ballChart_iff {z : unitBallDomain.Space} :
    z ∉ ballChart '' closedBall 0 1 ↔
      unitBallDomain.val z ≠ 0 ∧ 1 / 5 < ballHeight ‖unitBallDomain.val z‖ := by
  constructor
  · intro hz
    have h0 : unitBallDomain.val z ≠ 0 := fun h => hz ⟨0, by simp, unitBallDomain.val_injective (by
      rw [val_ballChart, h]; simp [ballPoint])⟩
    refine ⟨h0, not_le.1 fun hle => ?_⟩
    have hlt : ‖unitBallDomain.val z‖ < 1 := (norm_val_le z).lt_of_ne fun e => by
      rw [e, ballHeight, Real.log_one, mul_zero, add_zero, heightBend_eq (by norm_num)] at hle
      norm_num at hle
    obtain ⟨v, hv⟩ := exists_ballPoint_eq hlt
    refine hz ⟨v, mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => ?_),
      unitBallDomain.val_injective (by rw [val_ballChart, hv])⟩
    have hq : 1 < ‖v‖ ^ 2 := by nlinarith
    rw [← hv, ballHeight_norm_ballPoint (by linarith), div_le_iff₀ (by linarith)] at hle
    linarith
  · rintro ⟨h0, h5⟩ ⟨v, hv, rfl⟩
    rw [val_ballChart] at h0 h5
    exact absurd h5 (not_lt.2 (ballHeight_ballPoint_le (fun e => h0 (by rw [e]; simp [ballPoint]))
      (mem_closedBall_zero_iff.1 hv)))

/-- A point of the collar of the ball has a height over one half. -/
lemma val_collar_ne_zero_and_height (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    unitBallDomain.val (unitBallDomain.collar p) ≠ 0 ∧
      1 / 2 < ballHeight ‖unitBallDomain.val (unitBallDomain.collar p)‖ := by
  have hv : unitBallDomain.val (unitBallDomain.collar p) =
      RadialCollar.radius (-1) 1 (halfLineCoord p.2) • (p.1 : E3) := by
    show RadialCollar.collarMap 0 (-1) 1 (p.1, halfLineCoord p.2) = _
    rw [RadialCollar.collarMap, zero_add]
  refine ⟨hv ▸ smul_ne_zero (RadialCollar.radius_pos one_pos _).ne'
    (ne_zero_of_mem_unit_sphere p.1), ?_⟩
  have h := congrArg (fun q : UnitSphere 2 × Icc (0 : ℝ) 1 => (q.2 : ℝ))
    (ballToCylinder_collar (Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞) p)
  simp only [coe_snd_ballToCylinder] at h
  rw [h]
  show (1 / 2 : ℝ) < ((intervalFlip (intervalCollar p.2) : Icc (0 : ℝ) 1) : ℝ)
  rw [coe_intervalFlip_apply, coe_intervalCollar]
  linarith [collarProfile_lt_half (halfLineCoord p.2)]

/-- The collar misses the image of the unit ball of space. -/
lemma collar_notMem (p : UnitSphere 2 × EuclideanHalfSpace 1) :
    unitBallDomain.collar p ∉ ballChart '' closedBall 0 1 :=
  notMem_image_ballChart_iff.2 ⟨(val_collar_ne_zero_and_height p).1,
    lt_trans (by norm_num) (val_collar_ne_zero_and_height p).2⟩

/-- The map reaches every point of the cylinder over one fifth. -/
lemma exists_ballToCylinder_eq (Ω : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2)
    {x : UnitSphere 2 × Icc (0 : ℝ) 1} (hx : 1 / 5 < (x.2 : ℝ)) :
    ∃ z, z ∉ ballChart '' closedBall 0 1 ∧ ballToCylinder Ω z = x := by
  set ρ := Real.exp (((x.2 : ℝ) - 1) / 4)
  have hρ : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 (by linarith [x.2.2.2])
  have hn : ‖ρ • ((Ω.symm x.1 : UnitSphere 2) : E3)‖ = ρ := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.le]
  have hval : unitBallDomain.val (unitBallDomain.retract (ρ • ((Ω.symm x.1 : UnitSphere 2) : E3))) =
      ρ • ((Ω.symm x.1 : UnitSphere 2) : E3) :=
    unitBallDomain.val_retract (mem_closedBall_zero_iff.2 (hn.trans_le hρ1))
  have hh : ballHeight ρ = x.2 := by
    have e : 1 + 4 * Real.log ρ = x.2 := by rw [Real.log_exp]; ring
    rw [ballHeight_eq (by linarith), e]
  refine ⟨_, notMem_image_ballChart_iff.2 ⟨?_, by rwa [hval, hn, hh]⟩, Prod.ext ?_
    (Subtype.ext (by rw [coe_snd_ballToCylinder, hval, hn, hh]))⟩
  · rw [hval]
    exact smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere _)
  · show Ω (direction _) = _
    rw [hval]
    refine (congrArg Ω (Subtype.ext ?_)).trans (Ω.apply_symm_apply x.1)
    rw [coe_direction (smul_ne_zero hρ.ne' (ne_zero_of_mem_unit_sphere _)), hn,
      inv_smul_smul₀ hρ.ne']

end CouponBall

namespace SphereRow

open DecoratedSurface DecoratedCobordism CouponBall

variable {r : ℕ} [r.AtLeastTwo] {R : SphereRow r} {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2}
  (hL : R.IsRayShift L) (g : CouponColour (UnrolledWeightModule r) [] R.ends)
  (hP : ∃ e ∈ R.ends, Projective e.1) (f : CouponColour (UnrolledWeightModule r) R.ends [])
include hL

omit g hP f in
/-- The outgoing collar of the ball goes onto that of the cylinder, vector by vector. -/
lemma IsRayShift.differential_outCollar (q : UnitSphere 2 × EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    differential (collarModel 2) (collarModel 2) (ballToCylinder (sphereUpturn.trans L))
        (hL.bordism.outCollar q)
        (differential (collarModel 2) (collarModel 2) hL.bordism.outCollar q v) =
      differential (collarModel 2) (collarModel 2) R.sphere.identityBordism.outCollar q v := by
  have hz := (val_collar_ne_zero_and_height
    ((sphereUpturn.trans L).symm q.1, q.2)).1
  have h := mfderiv_comp q
    ((isLocalDiffeomorphAt_ballToCylinder (sphereUpturn.trans L) (z := hL.bordism.outCollar q)
      hz).mdifferentiableAt (by simp))
    (hL.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) q)
  rw [show ballToCylinder (sphereUpturn.trans L) ∘ hL.bordism.outCollar =
    R.sphere.identityBordism.outCollar from
      funext fun p => (ballToCylinder_outCollar _ hL.positive_trans p).trans rfl] at h
  exact (DFunLike.congr_fun h v).symm

omit g hP f in
/-- The outgoing collar of the ball goes onto that of the cylinder. -/
lemma IsRayShift.ballToCylinder_outCollar_eq (q : UnitSphere 2 × EuclideanHalfSpace 1) :
    ballToCylinder (sphereUpturn.trans L) (hL.bordism.outCollar q) =
      R.sphere.identityBordism.outCollar q :=
  (ballToCylinder_outCollar _ hL.positive_trans q).trans rfl

/-- The collar of the coupon ball is adapted. -/
theorem IsRayShift.hasAdaptedCollar_couponBall : (hL.couponBall g hP).HasAdaptedCollar := by
  set Ω := sphereUpturn.trans L
  have hcyl := R.sphere.hasAdaptedCollar_identityCylinder
  have hne : ∀ q, unitBallDomain.val (hL.bordism.outCollar q) ≠ 0 := fun q =>
    (val_collar_ne_zero_and_height (Ω.symm q.1, q.2)).1
  -- a strand in the collar and its image in the cylinder
  have key : ∀ (i : Fin R.ends.length), ∀ s ∈ Icc (0 : ℝ) 1, ∀ q,
      (legBand R.ends i s).proj = hL.bordism.outCollar q →
      (R.sphere.strandBand i (bandTime R.ends i s)).proj = R.sphere.identityBordism.outCollar q ∧
      tangentMap (collarModel 2) (collarModel 2) (ballToCylinder Ω) (legBand R.ends i s) =
        R.sphere.strandBand i (bandTime R.ends i s) := by
    intro i s hs q hq
    refine ⟨(hL.ballToCylinder_legBand_proj i hs).symm.trans
      ((congrArg _ hq).trans (hL.ballToCylinder_outCollar_eq q)), hL.tangentMap_legBand i hs ?_⟩
    have h := (val_collar_ne_zero_and_height (Ω.symm q.1, q.2)).2
    rw [show unitBallDomain.collar (Ω.symm q.1, q.2) = (legBand R.ends i s).proj from hq.symm,
      val_legBand i hs, norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg
        ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1)] at h
    exact one_fifth_le_of_lt_ballHeight (lt_trans (by norm_num) h)
  have hinj : ∀ q, Injective (differential (collarModel 2) (collarModel 2) (ballToCylinder Ω)
      (hL.bordism.outCollar q)) := fun q =>
    (bijective_differential (isLocalDiffeomorphAt_ballToCylinder Ω (hne q)) (by simp)).1
  refine ⟨⟨hL.bordism.isOpenEmbedding_outCollar, hL.bordism.isLocalDiffeomorph_outCollar,
    hL.bordism.isOrientationReversing_outCollar, fun _ => rfl, subset_rfl, fun j z => ?_,
    fun k p hp h => ?_, fun l => Fin.elim0 l, fun e t ht h => ?_⟩, fun e t ht j z he => ?_⟩
  · by_contra hn
    refine hL.turn_direction_notMem g hn ⟨j, ?_⟩
    exact (congrArg Prod.fst (hL.ballToCylinder_outCollar_eq ((R.point j).proj, z))).symm
  · obtain ⟨q, hq⟩ := h
    change hL.bordism.outCollar q = couponSquare p at hq
    exact collar_notMem (Ω.symm q.1, q.2) ⟨_, mem_closedBall_zero_iff.2
      (Skein.norm_radialCoupon_lt hp).le, hq.symm⟩
  · rcases e with e | i
    · exact e.elim0
    change Fin R.ends.length at i
    obtain ⟨q, hq⟩ := h
    obtain ⟨hq', -⟩ := key i t ht q hq.symm
    obtain ⟨b, hb, hv⟩ := hL.exists_velocity_legBand g i ht
    obtain ⟨j, z, w, hline, hcol, hvel, hw⟩ :=
      hcyl.strand (Sum.inr i) (bandTime R.ends i t) (bandTime_mem i ht) ⟨q, hq'.symm⟩
    obtain rfl : q = ((R.point j).proj, z) :=
      R.sphere.identityBordism.isOpenEmbedding_outCollar.injective (hq'.symm.trans hline)
    refine ⟨j, z, b • w, hq.symm, hcol, hinj ((R.point j).proj, z) ?_, ?_⟩
    · refine Eq.trans ?_ (hL.differential_outCollar ((R.point j).proj, z) (0, b • w)).symm
      refine Eq.trans ?_ ((map_smul (differential (collarModel 2) (collarModel 2)
        R.sphere.identityBordism.outCollar _) b ((0 : EuclideanSpace ℝ (Fin 2)), w)).symm.trans
          (congrArg _ (Prod.ext (smul_zero b) rfl)))
      rw [show hL.bordism.outCollar ((R.point j).proj, z) = (legBand R.ends i t).proj from hq]
      exact hv.trans (congrArg (b • ·) hvel)
    · show 0 < _ * (b * w 0)
      rw [mul_left_comm]
      exact mul_pos hb hw
  · rcases e with e | i
    · exact e.elim0
    change Fin R.ends.length at i
    change (legBand R.ends i t).proj = hL.bordism.outCollar ((R.point j).proj, z) at he
    obtain ⟨hq', hT⟩ := key i t ht _ he
    have hf := hcyl.framing (Sum.inr i) (bandTime R.ends i t) (bandTime_mem i ht) j z hq'
    refine hinj ((R.point j).proj, z) (Eq.trans ?_ (hL.differential_outCollar _ _).symm)
    refine Eq.trans ?_ hf
    show differential (collarModel 2) (collarModel 2) (ballToCylinder Ω)
      (hL.bordism.outCollar ((R.point j).proj, z)) (legBand R.ends i t).2 = _
    rw [show hL.bordism.outCollar ((R.point j).proj, z) = (legBand R.ends i t).proj from he.symm]
    exact congrArg (fun p : TangentBundle (collarModel 2) R.sphere.Tube =>
      (p.2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1))) hT

omit f in
/-- Every component of the coupon ball holds an arc with a projective colour. -/
lemma IsRayShift.exists_projective_edge (x : (hL.couponBall g hP).Carrier) :
    ∃ i, Projective ((hL.couponBall g hP).graph.edgeColour i) ∧
      ((hL.couponBall g hP).graph.edge i 0).proj ∈ connectedComponent x := by
  obtain ⟨e, he, hproj⟩ := hP
  obtain ⟨i, rfl⟩ := List.get_of_mem he
  refine ⟨i, hproj, ?_⟩
  have : PreconnectedSpace unitBallDomain.Space :=
    Subtype.preconnectedSpace (convex_closedBall (0 : E3) 1).isPreconnected
  rw [PreconnectedSpace.connectedComponent_eq_univ]
  trivial

/-- The coupon ball read backwards, with the coupon `f` in it. -/
@[reducible]
def IsRayShift.couponTest : DecoratedCobordism R.sphere (DecoratedSurface.empty r) :=
  (hL.couponBall g hP).reverseWith (fun _ => ⟨R.ends, [], f⟩) (fun _ => rfl) (fun _ => rfl)
    fun x _ => hL.exists_projective_edge g hP x

/-- The coupon ball read backwards followed by the coupon ball. -/
@[reducible]
def IsRayShift.cutCylinder : DecoratedCobordism R.sphere R.sphere :=
  (hL.couponTest g hP f).sumThroughEmpty (hL.couponBall g hP)

theorem IsRayShift.hasAdaptedCollar_cutCylinder : (hL.cutCylinder g hP f).HasAdaptedCollar :=
  (hL.hasAdaptedCollar_couponBall g hP).sumThroughEmpty

theorem IsRayShift.hasAdaptedInCollar_cutCylinder : (hL.cutCylinder g hP f).HasAdaptedInCollar :=
  ((hL.hasAdaptedCollar_couponBall g hP).reverseWith _ _ _).sumThroughEmpty

end SphereRow

end Canon

end
