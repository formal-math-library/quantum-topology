import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ReverseCobordism
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponBall

/-!
# The strands of a coupon ball in the cylinder of the sphere

The map of the ball onto the cylinder of the sphere of the row carries a strand of the coupon to
the vertical arc over its point, with its direction, and from the height one fifth on also with its
framing. So above that height the picture of the ball is that of the cylinder, and the picture of
the ball read backwards and turned upside down is that of the cylinder below the height four
fifths.

## Main definitions

* `Canon.CouponBall.bandTime`

## Main results

* `Canon.SphereRow.IsRayShift.map_ofGraph_graph`,
  `Canon.SphereRow.IsRayShift.map_ofGraph_reverseWith`
-/

noncomputable section

open Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff

namespace Canon

open SphereCurves (sphere₂)
open RadialCollar (direction)
open Skein (leftSign RibbonPicture RibbonPoint)
open CouponBall (legRay legUnit legBand legPoint edgeRadius portRadius)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace DecoratedSurface

variable {r : ℕ} [r.AtLeastTwo] (S : DecoratedSurface r)

lemma mdifferentiableAt_cylinderFlip (p : S.Tube) :
    MDifferentiableAt (collarModel 2) (collarModel 2)
      (Prod.map (id : S.surface.carrier → S.surface.carrier) intervalFlip) p :=
  mdifferentiableAt_id.prodMap (intervalFlip.mdifferentiable (by simp) p.2)

/-- The reflection in the middle height runs a vertical arc backwards with its framing. -/
lemma tangentMap_cylinderFlip_strandBand (i : Fin S.numPoints) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tangentMap (collarModel 2) (collarModel 2)
        (Prod.map (id : S.surface.carrier → S.surface.carrier) intervalFlip) (S.strandBand i t) =
      S.strandBand i (1 - t) ∧
      differential (collarModel 2) (collarModel 2)
          (Prod.map (id : S.surface.carrier → S.surface.carrier) intervalFlip)
          (S.verticalGraph.curve (Sum.inr i) t) (S.verticalGraph.velocity (Sum.inr i) t) =
        -S.verticalGraph.velocity (Sum.inr i) (1 - t) := by
  have hproj : ∀ u ∈ Icc (0 : ℝ) 1, Prod.map (id : S.surface.carrier → S.surface.carrier)
      intervalFlip (S.strandBand i u).proj = (S.strandBand i (1 - u)).proj := fun u hu => by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (intervalFlip (segmentHeight (S.sign i) u) : ℝ) = (segmentHeight (S.sign i) (1 - u) : ℝ)
    rw [coe_intervalFlip_apply, coe_segmentHeight _ hu,
      coe_segmentHeight _ (EmbeddedRibbonGraph.mapsTo_one_sub hu)]
    cases S.sign i <;> simp
  have hf := S.mdifferentiableAt_cylinderFlip (S.strandBand i t).proj
  refine ⟨Bundle.TotalSpace.ext (hproj t ht) (heq_of_eq ?_), ?_⟩
  · show mfderiv (collarModel 2) (collarModel 2)
      (Prod.map (id : S.surface.carrier → S.surface.carrier) intervalFlip) (S.strandBand i t).proj
      (S.strandVector i, (0 : EuclideanSpace ℝ (Fin 1))) =
        (S.strandVector i, (0 : EuclideanSpace ℝ (Fin 1)))
    erw [mfderiv_prodMap mdifferentiableAt_id (intervalFlip.mdifferentiable (by simp) _),
      mfderiv_id]
    exact Prod.ext rfl (map_zero (mfderiv (𝓡∂ 1) (𝓡∂ 1) intervalFlip (S.strandBand i t).proj.2))
  · refine Eq.trans ?_ (S.verticalGraph.mfderivWithin_edge_one_sub i ht)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
    have hc : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2)
        (fun u => (S.strandBand i u).proj) (Icc 0 1) t :=
      (((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
        (TangentSpace (collarModel 2))).comp_contMDiffOn (S.contMDiffOn_strandBand i)) t
          ht).mdifferentiableWithinAt (by simp)
    have h := mfderiv_comp_mfderivWithin t hf hc hu
    rw [mfderivWithin_congr
      (f₁ := Prod.map (id : S.surface.carrier → S.surface.carrier) intervalFlip ∘
        fun u => (S.strandBand i u).proj) (f := fun u => (S.strandBand i (1 - u)).proj)
      (fun u hu' => hproj u hu') (hproj t ht)] at h
    exact (DFunLike.congr_fun h (1 : ℝ)).symm

end DecoratedSurface

namespace CouponBall

variable {κ : Type*} {t : List (TangleEnd κ)}

/-- The time on the vertical arc of the image of the point of a strand. -/
def bandTime (t : List (TangleEnd κ)) (i : Fin t.length) (s : ℝ) : ℝ :=
  if (t.get i).2 then ballHeight (edgeRadius t i s) else 1 - ballHeight (edgeRadius t i s)

lemma ballHeight_edgeRadius_mem (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ballHeight (edgeRadius t i s) ∈ Icc (0 : ℝ) 1 :=
  ⟨(ballHeight_pos _).le, ballHeight_le_one
    ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1) (edgeRadius_mem i hs).2⟩

lemma bandTime_mem (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    bandTime t i s ∈ Icc (0 : ℝ) 1 := by
  have h := ballHeight_edgeRadius_mem i hs
  unfold bandTime
  split
  exacts [h, ⟨by linarith [h.2], by linarith [h.1]⟩]

/-- The time runs forwards. -/
lemma exists_hasDerivAt_bandTime (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ a > 0, HasDerivAt (bandTime t i) a s := by
  have hρ := (portRadius_pos i).trans_le (edgeRadius_mem i hs).1
  set d := 1 - portRadius t.length i
  have hd : 0 < d := sub_pos.2 (portRadius_lt_one i)
  set D := deriv heightBend (1 + 4 * Real.log (edgeRadius t i s))
  have hD : 0 < D := deriv_heightBend_pos _
  have h : ∀ {c : ℝ}, HasDerivAt (edgeRadius t i) c s →
      HasDerivAt (fun u => ballHeight (edgeRadius t i u)) (D * (4 * (c / edgeRadius t i s))) s :=
    fun hc => ((contDiff_heightBend.differentiable (by simp) _).hasDerivAt.comp s
      (((hc.log hρ.ne').const_mul 4).const_add 1) :)
  cases hb : (t.get i).2
  · refine ⟨D * (4 * (d / edgeRadius t i s)), by positivity, ?_⟩
    have hc : HasDerivAt (edgeRadius t i) (-d) s := by
      unfold edgeRadius
      simp only [hb, Bool.false_eq_true, if_false]
      simpa using (((hasDerivAt_id' s).const_sub 1).const_mul d).const_add (portRadius t.length i)
    unfold bandTime
    simp only [hb, Bool.false_eq_true, if_false]
    refine ((h hc).const_sub 1).congr_deriv ?_
    ring
  · refine ⟨D * (4 * (d / edgeRadius t i s)), by positivity, ?_⟩
    have hc : HasDerivAt (edgeRadius t i) d s := by
      unfold edgeRadius
      simp only [hb, if_true]
      simpa using ((hasDerivAt_id' s).const_mul d).const_add (portRadius t.length i)
    unfold bandTime
    simp only [hb, if_true]
    exact h hc

/-- Over one fifth every height is reached. -/
lemma exists_bandTime_eq (i : Fin t.length) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1)
    (h : 1 / 5 < if (t.get i).2 then τ else 1 - τ) :
    ∃ s ∈ Icc (0 : ℝ) 1, bandTime t i s = τ := by
  set x := if (t.get i).2 then τ else 1 - τ with hx
  have hx1 : x ≤ 1 := by
    simp only [hx]
    split <;> linarith [hτ.1, hτ.2]
  set ρ := Real.exp ((x - 1) / 4) with hρ
  have hh : ballHeight ρ = x := by
    have e : 1 + 4 * Real.log ρ = x := by rw [hρ, Real.log_exp]; ring
    rw [ballHeight_eq (by linarith), e]
  have hmem : ρ ∈ Icc (portRadius t.length i) 1 := by
    refine ⟨Real.exp_le_exp.2 ?_, Real.exp_le_one_iff.2 (by linarith)⟩
    have hq : ‖(22 / 25 : ℝ) • legRay t.length i‖ ^ 2 ≤ 1 := by
      have hp := abs_le.1 (Skein.abs_radialPlace_lt t.length i).le
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, mul_pow]
      nlinarith
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg ‖(22 / 25 : ℝ) • legRay t.length i‖]
  obtain ⟨s, hs, hsρ⟩ := exists_edgeRadius_eq i hmem
  refine ⟨s, hs, ?_⟩
  rw [bandTime, hsρ, hh, hx]
  cases (t.get i).2 <;> simp

/-- A strand avoids the centre. -/
lemma val_legBand_ne_zero (i : Fin t.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    unitBallDomain.val (legBand t i s).proj ≠ 0 := by
  rw [val_legBand i hs]
  exact smul_ne_zero ((portRadius_pos i).trans_le (edgeRadius_mem i hs).1).ne'
    fun e => by simpa [e] using norm_legUnit i

/-- Over the height one fifth the height is not bent. -/
lemma one_fifth_le_of_lt_ballHeight {ρ : ℝ} (h : 1 / 5 < ballHeight ρ) :
    1 / 5 ≤ 1 + 4 * Real.log ρ := by
  by_contra hlt
  have := (strictMono_of_deriv_pos deriv_heightBend_pos).monotone (not_le.1 hlt).le
  rw [heightBend_eq (show (1 : ℝ) / 10 ≤ 1 / 5 by norm_num)] at this
  rw [ballHeight] at h
  linarith

/-- Points of the chart within the radius one are low. -/
lemma ballHeight_ballPoint_le {v : EuclideanSpace ℝ (Fin 3)} (h0 : v ≠ 0) (hv : ‖v‖ ≤ 1) :
    ballHeight ‖ballPoint v‖ ≤ 1 / 5 := by
  set w := ‖v‖⁻¹ • v
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
  have hpos : 0 < ‖ballPoint v‖ := by
    rw [norm_ballPoint]
    exact mul_pos (ballFactor_pos (sq_nonneg _)) (norm_pos_iff.2 h0)
  refine (strictMonoOn_ballHeight.monotoneOn hpos
    (hpos.trans_le (norm_ballPoint_le (hv.trans hw.ge)))
    (norm_ballPoint_le (hv.trans hw.ge))).trans_eq ?_
  rw [ballHeight_norm_ballPoint (by rw [hw]; norm_num), hw]
  norm_num

end CouponBall

namespace SphereRow

open DecoratedSurface CouponBall

variable {r : ℕ} [r.AtLeastTwo] {R : SphereRow r} {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2}
  (hL : R.IsRayShift L)
include hL

/-- A strand goes onto the vertical arc over its point. -/
lemma IsRayShift.ballToCylinder_legBand_proj (i : Fin R.ends.length) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    ballToCylinder (sphereUpturn.trans L) (legBand R.ends i s).proj =
      (R.sphere.strandBand i (bandTime R.ends i s)).proj := by
  have hρ := (portRadius_pos i).trans_le (edgeRadius_mem i hs).1
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show sphereUpturn.trans L (direction _) = _
    rw [val_legBand i hs, direction_smul_legUnit i hρ, hL.turn_legPoint]
    rfl
  · rw [coe_snd_ballToCylinder, val_legBand i hs, norm_smul, norm_legUnit, mul_one,
      Real.norm_of_nonneg hρ.le]
    show _ = (segmentHeight (!(R.ends.get i).2) (bandTime R.ends i s) : ℝ)
    rw [coe_segmentHeight _ (bandTime_mem i hs), bandTime]
    cases (R.ends.get i).2 <;> simp

/-- A strand keeps its direction. -/
lemma IsRayShift.exists_velocity_legBand (g : CouponColour (UnrolledWeightModule r) [] R.ends)
    (i : Fin R.ends.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ a > (0 : ℝ), differential (collarModel 2) (collarModel 2)
        (ballToCylinder (sphereUpturn.trans L)) (legBand R.ends i s).proj
        ((CouponBall.graph g).velocity (Sum.inr i) s) =
      a • R.sphere.verticalGraph.velocity (Sum.inr i) (bandTime R.ends i s) := by
  obtain ⟨a, ha, hd⟩ := exists_hasDerivAt_bandTime i hs
  refine ⟨a, ha, ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) s :=
    (uniqueDiffOn_Icc one_pos s hs).uniqueMDiffWithinAt
  have hproj : ∀ {M : Type} [TopologicalSpace M]
      [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 2)) (EuclideanHalfSpace 1)) M]
      [IsManifold (collarModel 2) ∞ M] {b : ℝ → TangentBundle (collarModel 2) M},
      ContMDiffOn 𝓘(ℝ) (collarModel 2).tangent ∞ b (Icc 0 1) → ∀ u ∈ Icc (0 : ℝ) 1,
        MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2) (fun z => (b z).proj) (Icc 0 1) u :=
    fun hb u hu => (((Bundle.contMDiff_proj (n := ∞) (IB := collarModel 2)
      (TangentSpace (collarModel 2))).comp_contMDiffOn hb) u hu).mdifferentiableWithinAt (by simp)
  have h1 := mfderiv_comp_mfderivWithin s
    ((isLocalDiffeomorphAt_ballToCylinder (sphereUpturn.trans L)
      (val_legBand_ne_zero i hs)).mdifferentiableAt (by simp))
    (hproj (contMDiffOn_legBand i) s hs) hu
  have ht : HasMFDerivWithinAt 𝓘(ℝ) 𝓘(ℝ) (bandTime R.ends i) (Icc 0 1) s _ :=
    hd.hasFDerivAt.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := ((hproj (R.sphere.contMDiffOn_strandBand i) _
    (bandTime_mem i hs)).hasMFDerivWithinAt.comp s ht
      (fun u hu => bandTime_mem i hu)).mfderivWithin hu
  refine (DFunLike.congr_fun (h1.symm.trans ((mfderivWithin_congr
    (fun u hu' => hL.ballToCylinder_legBand_proj i hu')
    (hL.ballToCylinder_legBand_proj i hs)).trans h2)) (1 : ℝ)).trans ?_
  show mfderivWithin 𝓘(ℝ) (collarModel 2) (fun z => (R.sphere.strandBand i z).proj) (Icc 0 1)
    (bandTime R.ends i s) ((1 : ℝ) • a) = _
  rw [smul_eq_mul, one_mul]
  refine Eq.trans ?_ (map_smul (mfderivWithin 𝓘(ℝ) (collarModel 2)
    (fun z => (R.sphere.strandBand i z).proj) (Icc 0 1) (bandTime R.ends i s)) a (1 : ℝ))
  rw [smul_eq_mul, mul_one]
  rfl

/-- From the height one fifth on a strand keeps its framing. -/
lemma IsRayShift.tangentMap_legBand (i : Fin R.ends.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hh : 1 / 5 ≤ 1 + 4 * Real.log (edgeRadius R.ends i s)) :
    tangentMap (collarModel 2) (collarModel 2) (ballToCylinder (sphereUpturn.trans L))
        (legBand R.ends i s) =
      R.sphere.strandBand i (bandTime R.ends i s) := by
  set Ω := sphereUpturn.trans L
  set ρ := edgeRadius R.ends i s with hρdef
  have hρ : ρ ∈ Ioc (0 : ℝ) 1 :=
    ⟨(portRadius_pos i).trans_le (edgeRadius_mem i hs).1, (edgeRadius_mem i hs).2⟩
  have : Fact (finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hi : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) := contMDiff_coe_sphere
  set F : UnitSphere 2 → unitBallDomain.Space :=
    fun y => unitBallDomain.retract (ρ • (y : E3))
  have hmem : ∀ y : UnitSphere 2, ρ • (y : E3) ∈ unitBallDomain.carrier := fun y =>
    mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.1.le]
      exact hρ.2)
  have hsm : ContMDiff (𝓡 2) (collarModel 2) ∞ F :=
    unitBallDomain.contMDiffOn_retract.comp_contMDiff
      ((contDiff_const_smul ρ).contMDiff.comp hi) hmem
  have hval : unitBallDomain.val ∘ F = fun y : UnitSphere 2 => ρ • (y : E3) :=
    funext fun y => unitBallDomain.val_retract (hmem y)
  set p := legPoint R.ends.length i with hpdef
  have hFp : F p = (legBand R.ends i s).proj :=
    unitBallDomain.val_injective ((congrFun hval p).trans (val_legBand i hs).symm)
  obtain ⟨w, hwi, hwΩ⟩ := hL.exists_horizontal i
  -- the framing comes from the sphere of the radius of the point
  have hband : ((legBand R.ends i s).2 : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
      leftSign (R.ends.get i).2 • differential (𝓡 2) (collarModel 2) F p w := by
    refine (unitBallDomain.bijective_differential_val _).1
      ((differential_val_legBand i hs).trans (Eq.symm ?_))
    have h1 := mfderiv_comp p ((unitBallDomain.contMDiff_val (F p)).mdifferentiableAt (by simp))
      ((hsm p).mdifferentiableAt (by simp))
    have h2 := mfderiv_comp p (g := fun z : E3 => ρ • z)
      ((contDiff_const_smul ρ).differentiable (n := ∞) (by simp) _).mdifferentiableAt
      ((hi p).mdifferentiableAt (by simp))
    rw [hval] at h1
    rw [mfderiv_eq_fderiv, fderiv_fun_const_smul (differentiableAt_fun_id) ρ, fderiv_fun_id] at h2
    rw [← hFp]
    refine (map_smul _ _ _).trans (Eq.trans (congrArg (leftSign (R.ends.get i).2 • ·)
      (((DFunLike.congr_fun h1 w).symm).trans (DFunLike.congr_fun h2 w))) ?_)
    show leftSign (R.ends.get i).2 • (ρ • sphereIncl p w) = _
    rw [hwi, bandField_eq_of_le _ _ hh, smul_smul, smul_smul]
  have hproj := hL.ballToCylinder_legBand_proj i hs
  refine Bundle.TotalSpace.ext hproj (heq_of_eq ?_)
  show differential (collarModel 2) (collarModel 2) (ballToCylinder Ω) (legBand R.ends i s).proj
    (legBand R.ends i s).2 = (R.sphere.strandVector i, (0 : EuclideanSpace ℝ (Fin 1)))
  refine (congrArg _ hband).trans ((map_smul _ _ _).trans ?_)
  have hd := mfderiv_comp p
    ((isLocalDiffeomorphAt_ballToCylinder Ω (z := F p)
      (hFp ▸ val_legBand_ne_zero i hs)).mdifferentiableAt (by simp))
    ((hsm p).mdifferentiableAt (by simp))
  have hcomp : ballToCylinder Ω ∘ F =
      fun y => (Ω y, projIcc 0 1 zero_le_one (ballHeight ρ)) := funext fun y => by
    refine Prod.ext (congrArg Ω (Subtype.ext ?_)) ?_
    · show (direction ((unitBallDomain.val ∘ F) y) : E3) = y
      rw [hval, RadialCollar.coe_direction (smul_ne_zero hρ.1.ne' (ne_zero_of_mem_unit_sphere y)),
        norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.1.le,
        inv_smul_smul₀ hρ.1.ne']
    · show projIcc 0 1 zero_le_one (ballHeight ‖(unitBallDomain.val ∘ F) y‖) = _
      rw [hval, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hρ.1.le]
  rw [hcomp, mfderiv_prodMk (Ω.mdifferentiable (by simp) p) mdifferentiableAt_const,
    mfderiv_const, hFp] at hd
  refine Eq.trans (congrArg (leftSign (R.ends.get i).2 • ·) (DFunLike.congr_fun hd w).symm) ?_
  show leftSign (R.ends.get i).2 •
      ((differential (𝓡 2) (𝓡 2) Ω p w : EuclideanSpace ℝ (Fin 2)),
        (0 : EuclideanSpace ℝ (Fin 1))) = _
  rw [hwΩ]
  refine Prod.ext ?_ (smul_zero _)
  show _ = (if !(R.ends.get i).2 then (1 : ℝ) else -1) • _
  cases (R.ends.get i).2 <;> simp [leftSign] <;>
    first | exact (one_smul ℝ _).symm | exact (neg_one_smul ℝ _).symm

variable (g : CouponColour (UnrolledWeightModule r) [] R.ends)

/-- Above one fifth the picture of the coupon ball is that of the cylinder. -/
theorem IsRayShift.map_ofGraph_graph :
    ((RibbonPicture.ofGraph (CouponBall.graph g)).restrict
        {z | unitBallDomain.val z ≠ 0 ∧ 1 / 5 < ballHeight ‖unitBallDomain.val z‖}).map
        (ballToCylinder (sphereUpturn.trans L)) =
      ((RibbonPicture.ofGraph R.sphere.verticalGraph).restrict {p | 1 / 5 < (p.2 : ℝ)} :
        RibbonPicture _ _ (collarModel 2) R.sphere.Tube) := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨e | i, s, hs, a, ha, rfl⟩, -, hz⟩, rfl⟩
    · exact e.elim0
    change Fin R.ends.length at i
    change 1 / 5 < ballHeight ‖unitBallDomain.val (legBand R.ends i s).proj‖ at hz
    have hh : 1 / 5 ≤ 1 + 4 * Real.log (edgeRadius R.ends i s) := by
      rw [val_legBand i hs, norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg
        ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1)] at hz
      exact one_fifth_le_of_lt_ballHeight hz
    obtain ⟨b, hb, hv⟩ := hL.exists_velocity_legBand g i hs
    refine ⟨⟨Sum.inr i, bandTime R.ends i s, bandTime_mem i hs, a * b, mul_pos ha hb,
      Prod.ext (hL.tangentMap_legBand i hs hh) (Prod.ext ?_ rfl)⟩, ?_⟩
    · refine Bundle.TotalSpace.ext (hL.ballToCylinder_legBand_proj i hs) (heq_of_eq ?_)
      exact ((map_smul _ _ _).trans (congrArg (a • ·) hv)).trans (smul_smul _ _ _)
    · show 1 / 5 < ((ballToCylinder (sphereUpturn.trans L) (legBand R.ends i s).proj).2 : ℝ)
      rwa [coe_snd_ballToCylinder]
  · rintro ⟨⟨e | i, τ, hτ, a, ha, rfl⟩, hz⟩
    · exact e.elim0
    change Fin R.ends.length at i
    change 1 / 5 < (segmentHeight (!(R.ends.get i).2) τ : ℝ) at hz
    have hz' : 1 / 5 < if (R.ends.get i).2 then τ else 1 - τ := by
      rw [coe_segmentHeight _ hτ] at hz
      cases hu : (R.ends.get i).2 <;> simp [hu, -List.get_eq_getElem] at hz ⊢ <;> linarith
    obtain ⟨s, hs, rfl⟩ := exists_bandTime_eq i hτ hz'
    have hsz : 1 / 5 < ballHeight (edgeRadius R.ends i s) := by
      unfold bandTime at hz'
      cases hu : (R.ends.get i).2 <;> simp [hu, -List.get_eq_getElem] at hz' ⊢ <;> linarith
    have hh := one_fifth_le_of_lt_ballHeight hsz
    obtain ⟨b, hb, hv⟩ := hL.exists_velocity_legBand g i hs
    refine ⟨_, ⟨⟨Sum.inr i, s, hs, a / b, div_pos ha hb, rfl⟩, val_legBand_ne_zero i hs, ?_⟩,
      Prod.ext (hL.tangentMap_legBand i hs hh) (Prod.ext ?_ rfl)⟩
    · show 1 / 5 < ballHeight ‖unitBallDomain.val (legBand R.ends i s).proj‖
      rwa [val_legBand i hs, norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg
        ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1)]
    · refine Bundle.TotalSpace.ext (hL.ballToCylinder_legBand_proj i hs) (heq_of_eq ?_)
      refine ((map_smul _ _ _).trans (congrArg ((a / b) • ·) hv)).trans
        ((smul_smul _ _ _).trans ?_)
      rw [div_mul_cancel₀ _ hb.ne']
  · rintro ⟨_, ⟨⟨k, rfl⟩, ⟨q, hq⟩, h0, hz⟩, rfl⟩
    change unitBallDomain.val (couponSquare q) ≠ 0 at h0
    change 1 / 5 < ballHeight ‖unitBallDomain.val (couponSquare q)‖ at hz
    rw [val_couponSquare] at h0 hz
    exact absurd hz (not_lt.2 (ballHeight_ballPoint_le
      (fun e => h0 (by rw [e]; simp [ballPoint])) (Skein.norm_radialCoupon_lt hq).le))
  · rintro ⟨⟨k, -⟩, -⟩
    exact k.elim0

/-- Below four fifths the picture of the coupon ball read backwards and upside down is that of the
cylinder. -/
theorem IsRayShift.map_ofGraph_reverseWith
    (rev : Fin (CouponBall.graph g).numCoupons →
      CouponLabel (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))
    (hb : ∀ c, (rev c).bottom = ((CouponBall.graph g).label c).top)
    (ht : ∀ c, (rev c).top = ((CouponBall.graph g).label c).bottom) :
    ((RibbonPicture.ofGraph ((CouponBall.graph g).reverseWith rev hb ht)).restrict
        {z | unitBallDomain.val z ≠ 0 ∧ 1 / 5 < ballHeight ‖unitBallDomain.val z‖}).map
        (Prod.map (id : UnitSphere 2 → UnitSphere 2) intervalFlip ∘
          ballToCylinder (sphereUpturn.trans L)) =
      ((RibbonPicture.ofGraph R.sphere.verticalGraph).restrict {p | (p.2 : ℝ) < 4 / 5} :
        RibbonPicture _ _ (collarModel 2) R.sphere.Tube) := by
  set Φ : R.sphere.Tube → R.sphere.Tube :=
    Prod.map (id : UnitSphere 2 → UnitSphere 2) intervalFlip
  have hd : ∀ {z : unitBallDomain.Space}, unitBallDomain.val z ≠ 0 → ∀ v,
      differential (collarModel 2) (collarModel 2) (Φ ∘ ballToCylinder (sphereUpturn.trans L)) z v =
        differential (collarModel 2) (collarModel 2) Φ (ballToCylinder (sphereUpturn.trans L) z)
          (differential (collarModel 2) (collarModel 2)
            (ballToCylinder (sphereUpturn.trans L)) z v) :=
    fun hz v => DFunLike.congr_fun (mfderiv_comp _ (R.sphere.mdifferentiableAt_cylinderFlip _)
      ((isLocalDiffeomorphAt_ballToCylinder _ hz).mdifferentiableAt (by simp))) v
  have hflip : ∀ p : R.sphere.Tube, ((Φ p).2 : ℝ) = 1 - (p.2 : ℝ) := fun p =>
    coe_intervalFlip_apply p.2
  have hvel : ∀ (i : Fin R.ends.length) {u : ℝ}, u ∈ Icc (0 : ℝ) 1 →
      ((CouponBall.graph g).reverseWith rev hb ht).velocity (Sum.inr i) u =
        -(CouponBall.graph g).velocity (Sum.inr i) (1 - u) :=
    fun i _ hu => (CouponBall.graph g).mfderivWithin_edge_one_sub i hu
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨⟨e | i, u, hu, a, ha, rfl⟩, h0, hz⟩, rfl⟩
    · exact e.elim0
    change Fin R.ends.length at i
    change unitBallDomain.val (legBand R.ends i (1 - u)).proj ≠ 0 at h0
    have hs := EmbeddedRibbonGraph.mapsTo_one_sub hu
    obtain ⟨b, hb', hv⟩ := hL.exists_velocity_legBand g i hs
    change 1 / 5 < ballHeight ‖unitBallDomain.val (legBand R.ends i (1 - u)).proj‖ at hz
    have hd' : 1 / 5 <
        ((ballToCylinder (sphereUpturn.trans L) (legBand R.ends i (1 - u)).proj).2 : ℝ) := by
      rwa [coe_snd_ballToCylinder]
    rw [val_legBand i hs, norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg
      ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1)] at hz
    have hh := one_fifth_le_of_lt_ballHeight hz
    have hT := bandTime_mem i hs
    obtain ⟨hf₁, hf₂⟩ := R.sphere.tangentMap_cylinderFlip_strandBand i hT
    have hp := hL.ballToCylinder_legBand_proj i hs
    refine ⟨⟨Sum.inr i, 1 - bandTime R.ends i (1 - u), EmbeddedRibbonGraph.mapsTo_one_sub hT,
      a * b, mul_pos ha hb', Prod.ext ?_ (Prod.ext ?_ rfl)⟩, ?_⟩
    · refine Eq.trans ?_ hf₁
      refine Bundle.TotalSpace.ext (congrArg Φ hp) (heq_of_eq ?_)
      refine (hd h0 _).trans ?_
      have e := hL.tangentMap_legBand i hs hh
      rw [← e]
      rfl
    · refine Bundle.TotalSpace.ext ((congrArg Φ hp).trans (congrArg Bundle.TotalSpace.proj hf₁))
        (heq_of_eq ?_)
      refine (hd h0 _).trans ?_
      show differential (collarModel 2) (collarModel 2) Φ _
        (differential (collarModel 2) (collarModel 2) (ballToCylinder (sphereUpturn.trans L)) _
          (a • ((CouponBall.graph g).reverseWith rev hb ht).velocity (Sum.inr i) u)) = _
      rw [hvel i hu, map_smul, map_neg, hv, map_smul, map_neg, map_smul, hp]
      erw [hf₂]
      simp only [smul_neg, neg_neg, smul_smul]
    · show ((Φ (ballToCylinder (sphereUpturn.trans L) (legBand R.ends i (1 - u)).proj)).2 : ℝ) < _
      exact (hflip _).trans_lt (by linarith)
  · rintro ⟨⟨e | i, τ, hτ, a, ha, rfl⟩, hz⟩
    · exact e.elim0
    change Fin R.ends.length at i
    change (segmentHeight (!(R.ends.get i).2) τ : ℝ) < 4 / 5 at hz
    have hτ' := EmbeddedRibbonGraph.mapsTo_one_sub hτ
    have hz' : 1 / 5 < if (R.ends.get i).2 then 1 - τ else 1 - (1 - τ) := by
      rw [coe_segmentHeight _ hτ] at hz
      cases hu : (R.ends.get i).2 <;> simp [hu, -List.get_eq_getElem] at hz ⊢ <;> linarith
    obtain ⟨s, hs, hsτ⟩ := exists_bandTime_eq i hτ' hz'
    have hsz : 1 / 5 < ballHeight (edgeRadius R.ends i s) := by
      have e : bandTime R.ends i s = 1 - τ := hsτ
      unfold bandTime at e
      cases hu : (R.ends.get i).2 <;> simp [hu, -List.get_eq_getElem] at hz' e ⊢ <;> linarith
    have hh := one_fifth_le_of_lt_ballHeight hsz
    obtain ⟨b, hb', hv⟩ := hL.exists_velocity_legBand g i hs
    have h0 := val_legBand_ne_zero i hs
    have hp := hL.ballToCylinder_legBand_proj i hs
    obtain ⟨hf₁, hf₂⟩ := R.sphere.tangentMap_cylinderFlip_strandBand i (bandTime_mem i hs)
    rw [hsτ, sub_sub_cancel] at hf₁ hf₂
    refine ⟨_, ⟨⟨Sum.inr i, 1 - s, EmbeddedRibbonGraph.mapsTo_one_sub hs, a / b, div_pos ha hb',
      rfl⟩, ?_⟩, ?_⟩
    · show _ ∧ _
      simp only [RibbonPoint.framed, EmbeddedRibbonGraph.band, Sum.elim_inr, sub_sub_cancel]
      refine ⟨h0, ?_⟩
      rwa [val_legBand i hs, norm_smul, norm_legUnit, mul_one, Real.norm_of_nonneg
        ((portRadius_pos i).le.trans (edgeRadius_mem i hs).1)]
    · have hvel' := hvel i (EmbeddedRibbonGraph.mapsTo_one_sub hs)
      simp only [RibbonPoint.framed, RibbonPoint.direction, RibbonPoint.colour,
        EmbeddedRibbonGraph.band, EmbeddedRibbonGraph.curve, Sum.elim_inr, sub_sub_cancel]
      rw [hvel', sub_sub_cancel]
      refine Prod.ext ?_ (Prod.ext ?_ rfl)
      · refine Eq.trans ?_ hf₁
        rw [← hsτ]
        refine Bundle.TotalSpace.ext (congrArg Φ hp) (heq_of_eq ?_)
        refine (hd h0 _).trans ?_
        have e := hL.tangentMap_legBand i hs hh
        rw [← e]
        rfl
      · refine Bundle.TotalSpace.ext ((congrArg Φ hp).trans
          ((congrArg (fun z => Φ (R.sphere.strandBand i z).proj) hsτ).trans
            (congrArg Bundle.TotalSpace.proj hf₁))) (heq_of_eq ?_)
        refine (hd h0 _).trans ?_
        rw [map_smul, map_neg, hv, map_smul, map_neg, map_smul, hp, hsτ]
        erw [hf₂]
        simp only [smul_neg, neg_neg, smul_smul, div_mul_cancel₀ _ hb'.ne']
  · rintro ⟨_, ⟨⟨k, rfl⟩, ⟨q, hq⟩, h0, hz⟩, rfl⟩
    change unitBallDomain.val (couponSquare (EmbeddedRibbonGraph.turnOver q)) ≠ 0 at h0
    change 1 / 5 < ballHeight
      ‖unitBallDomain.val (couponSquare (EmbeddedRibbonGraph.turnOver q))‖ at hz
    rw [val_couponSquare] at h0 hz
    exact absurd hz (not_lt.2 (ballHeight_ballPoint_le (fun e => h0 (by rw [e]; simp [ballPoint]))
      (Skein.norm_radialCoupon_lt (EmbeddedRibbonGraph.mapsTo_turnOver hq)).le))
  · rintro ⟨⟨k, -⟩, -⟩
    exact k.elim0

end SphereRow

end Canon

end
