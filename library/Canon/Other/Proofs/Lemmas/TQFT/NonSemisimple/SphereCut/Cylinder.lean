import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.SpanningBranches
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.StepLayoutPicture
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CouponMirror
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.CylinderHalves

/-!
# The cylinder of a row cut along a middle sphere

The identity cylinder of the sphere of a row with a projective end is cut along a sphere into the
coupon ball read backwards and the coupon ball. The two balls show a coupon with radial legs, and
in the collar a point at the distance `q` from the centre has the height `4 / (q² + 4)` in the first
and `q² / (q² + 4)` in the second.

## Main definitions

* `Canon.CouponBall.cutChartIn`, `Canon.CouponBall.cutChartOut`, `Canon.CouponBall.cutMap`

## Main results

* `Canon.SphereRow.IsRayShift.isSphereCut_cutCylinder`
* `Canon.SphereRow.exists_isSphereCut_identityCylinder`
-/

noncomputable section

open CategoryTheory Set Function Metric Module Canon.Manifold
open scoped Manifold ContDiff

namespace Canon

open SphereCurves (sphere₂)
open RadialCollar (direction coe_direction)
open Skein (RibbonPicture RibbonPoint couponPicture radialPlace IsPositiveEmbedding IsCapPicture)
open ModifiedStrand (mirror)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace CouponBall

/-- The chart of the first ball of the cut: the chart of the coupon ball after the mirror. -/
def cutChartIn (v : EuclideanSpace ℝ (Fin 3)) : unitBallDomain.Space ⊕ unitBallDomain.Space :=
  Sum.inl (ballChart (mirror v))

/-- The chart of the second ball of the cut. -/
def cutChartOut (v : EuclideanSpace ℝ (Fin 3)) : unitBallDomain.Space ⊕ unitBallDomain.Space :=
  Sum.inr (ballChart v)

/-- The map of the two balls onto the cylinder, the first upside down. -/
def cutMap (Ω : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2) :
    unitBallDomain.Space ⊕ unitBallDomain.Space → UnitSphere 2 × Icc (0 : ℝ) 1 :=
  Sum.elim (Prod.map id intervalFlip ∘ ballToCylinder Ω) (ballToCylinder Ω)

variable (Ω : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2)

/-- The map in the first chart. -/
theorem cutMap_cutChartIn {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 / 2 ≤ ‖v‖ ^ 2) :
    (cutMap Ω (cutChartIn v)).1 = Ω (direction (mirror v)) ∧
      ((cutMap Ω (cutChartIn v)).2 : ℝ) = 4 / (‖v‖ ^ 2 + 4) := by
  obtain ⟨h1, h2⟩ := ballToCylinder_ballChart Ω (v := mirror v) (by rwa [norm_mirror])
  refine ⟨h1, ?_⟩
  show (intervalFlip (ballToCylinder Ω (ballChart (mirror v))).2 : ℝ) = _
  rw [coe_intervalFlip_apply, h2, norm_mirror, eq_div_iff (by positivity), sub_mul,
    div_mul_cancel₀ _ (by positivity)]
  ring

/-- The map in the second chart. -/
theorem cutMap_cutChartOut {v : EuclideanSpace ℝ (Fin 3)} (hv : 1 / 2 ≤ ‖v‖ ^ 2) :
    (cutMap Ω (cutChartOut v)).1 = Ω (direction v) ∧
      ((cutMap Ω (cutChartOut v)).2 : ℝ) = ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4) :=
  ballToCylinder_ballChart Ω hv

/-- The turn in the collar keeps the image in the cylinder. -/
theorem cutMap_sphereTurn {v : EuclideanSpace ℝ (Fin 3)} (hv : v ∈ collarShell) :
    cutMap Ω (cutChartIn v) = cutMap Ω (cutChartOut (sphereTurn v)) := by
  have h0 : 0 < ‖v‖ := zero_lt_one.trans hv.1
  obtain ⟨h1, h2⟩ := cutMap_cutChartIn Ω (v := v) (by nlinarith [hv.1])
  obtain ⟨h3, h4⟩ := cutMap_cutChartOut Ω (v := sphereTurn v)
    (by nlinarith [(sphereTurn_mem_collarShell hv).1])
  refine Prod.ext (h1.trans (h3.trans (congrArg Ω (Subtype.ext ?_))).symm)
    (Subtype.ext (h2.trans (h4.trans ?_).symm))
  · have hm : mirror v ≠ 0 := norm_pos_iff.1 (by rwa [norm_mirror])
    have hs : sphereTurn v ≠ 0 := norm_pos_iff.1 (by rw [norm_sphereTurn]; positivity)
    rw [coe_direction hs, coe_direction hm, norm_sphereTurn, norm_mirror, sphereTurn, smul_smul]
    congr 1
    field_simp
  · rw [norm_sphereTurn]
    field_simp
    ring

/-- The mirror keeps the balls about the centre. -/
lemma image_cutChartIn (a : ℝ) :
    cutChartIn '' closedBall 0 a = Sum.inl '' (ballChart '' closedBall 0 a) := by
  rw [image_image]
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨v, hv, rfl⟩ <;>
    refine ⟨mirror v, mem_closedBall_zero_iff.2 ((norm_mirror v).trans_le
      (mem_closedBall_zero_iff.1 hv)), ?_⟩
  · rfl
  · show Sum.inl (ballChart (mirror (mirror v))) = _
    rw [mirror_mirror]

lemma image_cutChartOut (a : ℝ) :
    cutChartOut '' closedBall 0 a = Sum.inr '' (ballChart '' closedBall 0 a) := by
  rw [image_image]
  rfl

variable {Ω}

/-- Points of the two halves with one image lie over the collar, by the turn. -/
lemma exists_collarShell_of_eq {z w : unitBallDomain.Space}
    (hz : z ∉ ballChart '' closedBall 0 1) (hw : w ∉ ballChart '' closedBall 0 1)
    (h : cutMap Ω (Sum.inl z) = cutMap Ω (Sum.inr w)) :
    ∃ v ∈ collarShell, Sum.inl z = cutChartIn v ∧ Sum.inr w = cutChartOut (sphereTurn v) := by
  obtain ⟨hz0, hz5⟩ := notMem_image_ballChart_iff.1 hz
  obtain ⟨hw0, hw5⟩ := notMem_image_ballChart_iff.1 hw
  have hh : 1 - ballHeight ‖unitBallDomain.val z‖ = ballHeight ‖unitBallDomain.val w‖ := by
    have e := congrArg (fun q : UnitSphere 2 × Icc (0 : ℝ) 1 => (q.2 : ℝ)) h
    simpa [cutMap, coe_intervalFlip_apply, coe_snd_ballToCylinder] using e
  have hlt : ‖unitBallDomain.val z‖ < 1 := (norm_val_le z).lt_of_ne fun e => by
    rw [e, ballHeight, Real.log_one, mul_zero, add_zero, heightBend_eq (by norm_num)] at hh
    linarith
  obtain ⟨u, hu⟩ := exists_ballPoint_eq hlt
  have huz : ballChart u = z := unitBallDomain.val_injective (by rw [val_ballChart, hu])
  have hu1 : 1 < ‖u‖ := not_le.1 fun hle => hz ⟨u, mem_closedBall_zero_iff.2 hle, huz⟩
  have hq := ballHeight_norm_ballPoint (v := u) (by nlinarith)
  rw [hu] at hq
  have hu4 : ‖u‖ < 4 := by
    by_contra hge
    rw [not_lt] at hge
    have h45 : ‖u‖ ^ 2 / (‖u‖ ^ 2 + 4) < 4 / 5 := by linarith
    rw [div_lt_iff₀ (by positivity)] at h45
    nlinarith
  set v := mirror u with hv
  have hvs : v ∈ collarShell := by
    show 1 < ‖v‖ ∧ ‖v‖ < 4
    rw [hv, norm_mirror]
    exact ⟨hu1, hu4⟩
  have hin : Sum.inl z = cutChartIn v := by
    show _ = Sum.inl (ballChart (mirror (mirror u)))
    rw [mirror_mirror, huz]
  refine ⟨v, hvs, hin, congrArg Sum.inr ?_⟩
  have hout : ballChart (sphereTurn v) ∉ ballChart '' closedBall 0 1 := fun ⟨x, hx, e⟩ => by
    have := (sphereTurn_mem_collarShell hvs).1
    rw [isPositiveEmbedding_ballChart.1.injective e] at hx
    linarith [mem_closedBall_zero_iff.1 hx]
  exact injOn_ballToCylinder Ω hw0 (notMem_image_ballChart_iff.1 hout).1
    (h.symm.trans ((congrArg (cutMap Ω) hin).trans (cutMap_sphereTurn Ω hvs)))

/-- The union of the two closed balls of the cut. -/
abbrev cutBalls : Set (unitBallDomain.Space ⊕ unitBallDomain.Space) :=
  cutChartIn '' closedBall 0 1 ∪ cutChartOut '' closedBall 0 1

lemma cutBalls_eq : cutBalls =
    Sum.inl '' (ballChart '' closedBall 0 1) ∪ Sum.inr '' (ballChart '' closedBall 0 1) := by
  rw [cutBalls, image_cutChartIn, image_cutChartOut]

lemma inl_notMem_cutBalls {z : unitBallDomain.Space} :
    Sum.inl z ∉ cutBalls ↔ z ∉ ballChart '' closedBall 0 1 := by
  simp [cutBalls_eq]

lemma inr_notMem_cutBalls {z : unitBallDomain.Space} :
    Sum.inr z ∉ cutBalls ↔ z ∉ ballChart '' closedBall 0 1 := by
  simp [cutBalls_eq]

lemma isClosed_cutBalls : IsClosed cutBalls :=
  ((isCompact_closedBall (0 : E3) 1).image (continuous_inl.comp
    (isPositiveEmbedding_ballChart.1.continuous.comp mirror.continuous))).isClosed.union
    ((isCompact_closedBall (0 : E3) 1).image
      (continuous_inr.comp isPositiveEmbedding_ballChart.1.continuous)).isClosed

/-- The first chart is positive for the opposite orientation of the first ball. -/
lemma isPositiveEmbedding_cutChartIn :
    IsPositiveEmbedding ((-unitBallDomain.orientation).sum unitBallDomain.orientation)
      cutChartIn := by
  have hemb := isPositiveEmbedding_ballChart
  refine Skein.isPositiveEmbedding_of_isOrientationPreserving
    (ContMDiff.inl.comp (hemb.2.1.comp mirror.contDiff.contMDiff))
    (Sum.inl_injective.comp (hemb.1.injective.comp mirror.injective)) fun v => ?_
  have hloc : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ mirror v :=
    mirror.toDiffeomorph.isLocalDiffeomorph v
  have hm : PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) mirror v :=
    (preservesOrientationAt_or_neg (bijective_differential hloc (by simp))).resolve_left fun h => by
      have hdet := (preservesOrientation_self_iff_det_pos _ _).1 h
      rw [differential, mfderiv_eq_fderiv, show fderiv ℝ mirror v = _ from mirror.fderiv] at hdet
      linarith [ModifiedStrand.det_mirror, hdet]
  have hd := (hemb.2.1 (mirror v)).mdifferentiableAt (by simp)
  exact PreservesOrientationAt.comp
    ((-unitBallDomain.orientation).isOrientationPreserving_inl unitBallDomain.orientation _)
    (PreservesOrientationAt.comp (f := mirror) (g := ballChart)
      (preservesOrientationAt_neg_neg_iff.2 (hemb.isOrientationPreserving _)) hm hd
      mirror.differentiableAt.mdifferentiableAt)
    (mdifferentiableAt_inl _) (hd.comp v mirror.differentiableAt.mdifferentiableAt)

variable (Ω)

/-- The upper half upside down is a local diffeomorphism. -/
lemma isLocalDiffeomorphAt_flip {z : unitBallDomain.Space} (hz : unitBallDomain.val z ≠ 0) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞
      (Prod.map id intervalFlip ∘ ballToCylinder Ω) z :=
  (isLocalDiffeomorphAt_ballToCylinder Ω hz).comp (K := collarModel 2)
    (P := UnitSphere 2 × Icc (0 : ℝ) 1)
    (((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).isLocalDiffeomorph _).prodMap
      (intervalFlip.isLocalDiffeomorph _))

/-- Off the balls the map is a local diffeomorphism. -/
lemma isLocalDiffeomorphAt_cutMap {p : unitBallDomain.Space ⊕ unitBallDomain.Space}
    (hp : p ∉ cutBalls) :
    IsLocalDiffeomorphAt (collarModel 2) (collarModel 2) ∞ (cutMap Ω) p := by
  rcases p with z | z
  · exact IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_inl z)
      (isLocalDiffeomorphAt_flip Ω (notMem_image_ballChart_iff.1 (inl_notMem_cutBalls.1 hp)).1)
  · exact IsLocalDiffeomorphAt.of_comp_right (isLocalDiffeomorph_inr z)
      (isLocalDiffeomorphAt_ballToCylinder Ω
        (notMem_image_ballChart_iff.1 (inr_notMem_cutBalls.1 hp)).1)

/-- Off the balls the map keeps orientations, the first ball having the opposite one. -/
lemma preservesOrientationAt_cutMap (hΩ : IsOrientationPreserving (ManifoldOrientation.sphere 2)
    (ManifoldOrientation.sphere 2) Ω) {p : unitBallDomain.Space ⊕ unitBallDomain.Space}
    (hp : p ∉ cutBalls) :
    PreservesOrientationAt ((-unitBallDomain.orientation).sum unitBallDomain.orientation)
      sphere₂.cylinderOrientation (cutMap Ω) p := by
  have hd := (isLocalDiffeomorphAt_cutMap Ω hp).mdifferentiableAt (by simp)
  rcases p with z | z
  · have hz := (notMem_image_ballChart_iff.1 (inl_notMem_cutBalls.1 hp)).1
    refine PreservesOrientationAt.of_comp_right
      ((-unitBallDomain.orientation).isOrientationPreserving_inl unitBallDomain.orientation z) ?_
      hd (mdifferentiableAt_inl z)
    have hflip : IsOrientationPreserving sphere₂.cylinderOrientation (-sphere₂.cylinderOrientation)
        (Prod.map (id : UnitSphere 2 → UnitSphere 2) intervalFlip) := by
      show IsOrientationPreserving
        ((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.Icc 0 1))
        (-((ManifoldOrientation.sphere 2).prod (ManifoldOrientation.Icc 0 1))) _
      rw [ManifoldOrientation.neg_prod_right]
      exact (isOrientationPreserving_id _).prodMap isOrientationReversing_intervalFlip
        mdifferentiable_id (intervalFlip.mdifferentiable (by simp))
    refine preservesOrientationAt_neg_neg_iff.1 ?_
    rw [neg_neg]
    show PreservesOrientationAt _ _ (Prod.map id intervalFlip ∘ ballToCylinder Ω) z
    exact PreservesOrientationAt.comp (hflip _)
      (preservesOrientationAt_ballToCylinder Ω hΩ hz)
      (mdifferentiableAt_id.prodMap (intervalFlip.mdifferentiable (by simp) _))
      ((isLocalDiffeomorphAt_ballToCylinder Ω hz).mdifferentiableAt (by simp))
  · exact PreservesOrientationAt.of_comp_right
      ((-unitBallDomain.orientation).isOrientationPreserving_inr unitBallDomain.orientation z)
      (preservesOrientationAt_ballToCylinder Ω hΩ
        (notMem_image_ballChart_iff.1 (inr_notMem_cutBalls.1 hp)).1)
      hd (mdifferentiableAt_inr z)

/-- The map reaches the whole cylinder from outside the balls. -/
lemma image_compl_cutBalls : cutMap Ω '' cutBallsᶜ = univ := by
  refine eq_univ_of_forall fun x => ?_
  by_cases hx : 1 / 5 < (x.2 : ℝ)
  · obtain ⟨z, hz, hzx⟩ := exists_ballToCylinder_eq Ω hx
    exact ⟨Sum.inr z, inr_notMem_cutBalls.2 hz, hzx⟩
  · obtain ⟨z, hz, hzx⟩ := exists_ballToCylinder_eq Ω (x := (x.1, intervalFlip x.2))
      (by show (1 / 5 : ℝ) < (intervalFlip x.2 : ℝ); rw [coe_intervalFlip_apply]; linarith)
    refine ⟨Sum.inl z, inl_notMem_cutBalls.2 hz, ?_⟩
    exact (congrArg (Prod.map id intervalFlip) hzx).trans
      (Prod.ext rfl (intervalFlip.symm_apply_apply _))

/-- Off the balls two points have one image only by the turn in the collar. -/
lemma eq_or_exists_of_cutMap_eq : ∀ p ∉ cutBalls, ∀ q ∉ cutBalls, cutMap Ω p = cutMap Ω q →
    p = q ∨ ∃ v ∈ collarShell, (p = cutChartIn v ∧ q = cutChartOut (sphereTurn v)) ∨
      (q = cutChartIn v ∧ p = cutChartOut (sphereTurn v)) := by
  rintro (z | z) hp (w | w) hq he
  · refine Or.inl (congrArg Sum.inl (injOn_ballToCylinder Ω
      (notMem_image_ballChart_iff.1 (inl_notMem_cutBalls.1 hp)).1
      (notMem_image_ballChart_iff.1 (inl_notMem_cutBalls.1 hq)).1 ?_))
    exact ((Diffeomorph.refl (𝓡 2) (UnitSphere 2) ∞).prodCongr intervalFlip).injective he
  · obtain ⟨v, hv, h₁, h₂⟩ := exists_collarShell_of_eq (inl_notMem_cutBalls.1 hp)
      (inr_notMem_cutBalls.1 hq) he
    exact Or.inr ⟨v, hv, Or.inl ⟨h₁, h₂⟩⟩
  · obtain ⟨v, hv, h₁, h₂⟩ := exists_collarShell_of_eq (inl_notMem_cutBalls.1 hq)
      (inr_notMem_cutBalls.1 hp) he.symm
    exact Or.inr ⟨v, hv, Or.inr ⟨h₁, h₂⟩⟩
  · exact Or.inl (congrArg Sum.inr (injOn_ballToCylinder Ω
      (notMem_image_ballChart_iff.1 (inr_notMem_cutBalls.1 hp)).1
      (notMem_image_ballChart_iff.1 (inr_notMem_cutBalls.1 hq)).1 he))

section Pictures

variable {r : ℕ} [r.AtLeastTwo] {t : List (TangleEnd (UnrolledWeightModule r))}
  (g : CouponColour (UnrolledWeightModule r) [] t) (f : CouponColour (UnrolledWeightModule r) t [])

/-- The graphs of the two balls. -/
abbrev cutGraph : EmbeddedRibbonGraph (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) (collarModel 2)
    (unitBallDomain.Space ⊕ unitBallDomain.Space) :=
  ((graph g).reverseWith (fun _ => ⟨t, [], f⟩) (fun _ => rfl) fun _ => rfl).disjointSum (graph g)

/-- The first ball shows the coupon with legs below. -/
lemma restrict_cutGraph_in :
    (RibbonPicture.ofGraph (cutGraph g f)).restrict (cutChartIn '' closedBall 0 4) =
      ((couponPicture ⟨t, [], f⟩).map cutChartIn :
        RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          (collarModel 2) (unitBallDomain.Space ⊕ unitBallDomain.Space)) := by
  rw [cutGraph, ofGraph_disjointSum, RibbonPicture.restrict_union, RibbonPicture.restrict_map,
    RibbonPicture.restrict_map, image_cutChartIn, preimage_image_eq _ Sum.inl_injective,
    preimage_inr_image_inl, restrict_reverseWith_graph g f,
    RibbonPicture.map_map _
      ((isPositiveEmbedding_ballChart.2.1.comp mirror.contDiff.contMDiff).mdifferentiable (by simp))
      mdifferentiableAt_inl]
  simp [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons, RibbonPicture.restrict,
    RibbonPicture.map]
  exact ⟨rfl, rfl⟩

/-- The second ball shows the coupon with legs above. -/
lemma restrict_cutGraph_out :
    (RibbonPicture.ofGraph (cutGraph g f)).restrict (cutChartOut '' closedBall 0 4) =
      ((couponPicture ⟨[], t, g⟩).map cutChartOut :
        RibbonPicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
          (collarModel 2) (unitBallDomain.Space ⊕ unitBallDomain.Space)) := by
  rw [cutGraph, ofGraph_disjointSum, RibbonPicture.restrict_union, RibbonPicture.restrict_map,
    RibbonPicture.restrict_map, image_cutChartOut, preimage_image_eq _ Sum.inr_injective,
    preimage_inl_image_inr, restrict_graph g,
    RibbonPicture.map_map _ (isPositiveEmbedding_ballChart.2.1.mdifferentiable (by simp))
      mdifferentiableAt_inr]
  simp [RibbonPicture.union, RibbonPicture.ribbons, RibbonPicture.coupons, RibbonPicture.restrict,
    RibbonPicture.map]
  exact ⟨rfl, rfl⟩

/-- Off the balls the pictures are pushed to the cylinder ball by ball. -/
lemma map_cutMap_restrict
    (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
      (collarModel 2) unitBallDomain.Space) :
    (((RibbonPicture.ofGraph G).restrict (Sum.inl ⁻¹' cutBallsᶜ)).map Sum.inl :
        RibbonPicture _ _ (collarModel 2) (unitBallDomain.Space ⊕ unitBallDomain.Space)).map
        (cutMap Ω) =
      (((RibbonPicture.ofGraph G).restrict (Sum.inl ⁻¹' cutBallsᶜ)).map
        (Prod.map id intervalFlip ∘ ballToCylinder Ω) :
          RibbonPicture _ _ (collarModel 2) (UnitSphere 2 × Icc (0 : ℝ) 1)) ∧
    (((RibbonPicture.ofGraph G).restrict (Sum.inr ⁻¹' cutBallsᶜ)).map Sum.inr :
        RibbonPicture _ _ (collarModel 2) (unitBallDomain.Space ⊕ unitBallDomain.Space)).map
        (cutMap Ω) =
      (((RibbonPicture.ofGraph G).restrict (Sum.inr ⁻¹' cutBallsᶜ)).map (ballToCylinder Ω) :
          RibbonPicture _ _ (collarModel 2) (UnitSphere 2 × Icc (0 : ℝ) 1)) := by
  constructor <;> refine DecoratedCobordism.map_map_at ?_ ?_ ?_
  any_goals (rintro _ ⟨⟨e, u, hu, a, ha, rfl⟩, -⟩; rfl)
  · exact fun d _ => mdifferentiableAt_inl _
  · exact fun d hd => (isLocalDiffeomorphAt_cutMap Ω hd.2).mdifferentiableAt (by simp)
  · exact fun d _ => mdifferentiableAt_inr _
  · exact fun d hd => (isLocalDiffeomorphAt_cutMap Ω hd.2).mdifferentiableAt (by simp)

end Pictures

end CouponBall

/-- Classes pulled back along two composites that agree are equal. -/
private lemma map_map_eq_of_comp_eq {X Y W Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace W] [TopologicalSpace Z] {A : Type} [AddCommGroup A] {s : Set X} {u : Set Y}
    {v : Set W} {t : Set Z} (f : C(X, Y)) (j : C(X, W)) (p : C(Y, Z)) (q : C(W, Z))
    (h : p.comp f = q.comp j) (hf : MapsTo f s u) (hj : MapsTo j s v) (hp : MapsTo p u t)
    (hq : MapsTo q v t) (c : RelativeCohomologyOne Z A t) :
    RelativeCohomologyOne.map f hf (RelativeCohomologyOne.map p hp c) =
      RelativeCohomologyOne.map j hj (RelativeCohomologyOne.map q hq c) :=
  (RelativeCohomologyOne.map_map _ _ _ _ _).trans
    ((RelativeCohomologyOne.map_congr h _ _ _).trans
      (RelativeCohomologyOne.map_map _ _ _ _ _).symm)

namespace SphereRow

open DecoratedSurface DecoratedCobordism CouponBall

variable {r : ℕ} [r.AtLeastTwo] {R : SphereRow r} {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2}
  (hL : R.IsRayShift L) (g : CouponColour (UnrolledWeightModule r) [] R.ends)
  (hP : ∃ e ∈ R.ends, Projective e.1) (f : CouponColour (UnrolledWeightModule r) R.ends [])
include hL

omit hP in
/-- Off the balls the two pictures together are that of the cylinder. -/
lemma IsRayShift.map_cutGraph :
    ((RibbonPicture.ofGraph (cutGraph g f)).restrict cutBallsᶜ).map
        (cutMap (sphereUpturn.trans L)) =
      (RibbonPicture.ofGraph R.sphere.verticalGraph :
        RibbonPicture _ _ (collarModel 2) R.sphere.Tube) := by
  set Ω := sphereUpturn.trans L
  have h₁ : Sum.inl ⁻¹' cutBallsᶜ = {z : unitBallDomain.Space |
      unitBallDomain.val z ≠ 0 ∧ 1 / 5 < ballHeight ‖unitBallDomain.val z‖} :=
    Set.ext fun z => inl_notMem_cutBalls.trans notMem_image_ballChart_iff
  have h₂ : Sum.inr ⁻¹' cutBallsᶜ = {z : unitBallDomain.Space |
      unitBallDomain.val z ≠ 0 ∧ 1 / 5 < ballHeight ‖unitBallDomain.val z‖} :=
    Set.ext fun z => inr_notMem_cutBalls.trans notMem_image_ballChart_iff
  rw [cutGraph, ofGraph_disjointSum, RibbonPicture.restrict_union, RibbonPicture.restrict_map,
    RibbonPicture.restrict_map]
  have e₁ := hL.map_ofGraph_reverseWith g (fun _ => ⟨R.ends, [], f⟩) (fun _ => rfl) fun _ => rfl
  have e₂ := hL.map_ofGraph_graph g
  rw [← h₁] at e₁
  rw [← h₂] at e₂
  refine (RibbonPicture.map_union _ _ _).trans ((congrArg₂ RibbonPicture.union
    ((map_cutMap_restrict Ω _).1.trans e₁) ((map_cutMap_restrict Ω _).2.trans e₂)).trans ?_)
  refine Prod.ext (Set.ext fun d => ⟨?_, fun hd => ?_⟩) (Set.ext fun c => ⟨?_, ?_⟩)
  · rintro (h | h) <;> exact h.1
  · rcases le_or_gt ((d.framed.proj : R.sphere.Tube).2 : ℝ) (1 / 5) with h | h
    · exact Or.inl ⟨hd, show _ < (4 / 5 : ℝ) by linarith⟩
    · exact Or.inr ⟨hd, h⟩
  · rintro (h | h) <;> exact h.1
  · rintro ⟨k, -⟩
    exact k.elim0

omit f in
/-- Off the unit ball of space the class of the coupon ball is that of the cylinder. -/
lemma IsRayShift.exists_class_couponBall :
    ∃ (F : C(↥((hL.couponBall g hP).graph.image ∪ ballChart '' closedBall 0 1)ᶜ,
        R.sphere.identityCylinder.Complement))
      (hF : MapsTo F (Subtype.val ⁻¹' (hL.couponBall g hP).basePoints)
        (Subtype.val ⁻¹' R.sphere.identityCylinder.basePoints))
      (J : C(↥((hL.couponBall g hP).graph.image ∪ ballChart '' closedBall 0 1)ᶜ,
        (hL.couponBall g hP).Complement))
      (hJ : MapsTo J (Subtype.val ⁻¹' (hL.couponBall g hP).basePoints)
        (Subtype.val ⁻¹' (hL.couponBall g hP).basePoints)),
      (∀ p, (F p).1 = ballToCylinder (sphereUpturn.trans L) p.1) ∧
        (∀ p, (J p).1 = p.1) ∧
        RelativeCohomologyOne.map F hF R.sphere.identityCylinder.omega =
          RelativeCohomologyOne.map J hJ (hL.couponBall g hP).omega := by
  set Ω := sphereUpturn.trans L
  let G : Set unitBallDomain.Space :=
    ((CouponBall.graph g).image ∪ ballChart '' closedBall 0 1)ᶜ
  have hG : ∀ p : ↥G, unitBallDomain.val p.1 ≠ 0 := fun p =>
    (notMem_image_ballChart_iff.1 fun h => p.2 (Or.inr h)).1
  have hpts : ∀ p : ↥G, ballToCylinder Ω p.1 ∈ R.sphere.verticalGraph.imageᶜ := fun p hm =>
    hL.turn_direction_notMem g (fun h => p.2 (Or.inl h)) (R.sphere.mem_image_verticalGraph.1 hm)
  let F : C(↥G, R.sphere.identityCylinder.Complement) :=
    ⟨fun p => ⟨ballToCylinder Ω p.1, hpts p⟩,
      ((continuousOn_ballToCylinder Ω).comp_continuous continuous_subtype_val hG).subtype_mk _⟩
  let J : C(↥G, ↥(CouponBall.graph g).imageᶜ) :=
    ⟨fun p => ⟨p.1, fun h => p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hF : MapsTo F (Subtype.val ⁻¹' (hL.couponBall g hP).basePoints)
      (Subtype.val ⁻¹' R.sphere.identityCylinder.basePoints) := by
    rintro p (⟨y, -, -⟩ | ⟨y, hy, e⟩)
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
    · refine Or.inr ⟨y, hy, ?_⟩
      exact ((congrArg (ballToCylinder Ω) e).symm.trans
        (hL.ballToCylinder_outCollar_eq (y, 0))).symm
  have hcomp : R.sphere.tubeProjection.comp F = (hL.projection g).comp J :=
    ContinuousMap.ext fun p => Subtype.ext rfl
  refine ⟨F, hF, J, fun _ h => h, fun _ => rfl, fun _ => rfl, ?_⟩
  exact map_map_eq_of_comp_eq F J R.sphere.tubeProjection (hL.projection g) hcomp hF _
    R.sphere.mapsTo_tubeProjection (hL.mapsTo_projection g) R.sphere.omega

/-- Off the unit ball of space the class of the test is that of the cylinder upside down. -/
lemma IsRayShift.exists_class_couponTest :
    ∃ (F : C(↥((hL.couponTest g hP f).graph.image ∪ ballChart '' closedBall 0 1)ᶜ,
        R.sphere.identityCylinder.Complement))
      (hF : MapsTo F (Subtype.val ⁻¹' (hL.couponTest g hP f).basePoints)
        (Subtype.val ⁻¹' R.sphere.identityCylinder.basePoints))
      (J : C(↥((hL.couponTest g hP f).graph.image ∪ ballChart '' closedBall 0 1)ᶜ,
        (hL.couponTest g hP f).Complement))
      (hJ : MapsTo J (Subtype.val ⁻¹' (hL.couponTest g hP f).basePoints)
        (Subtype.val ⁻¹' (hL.couponTest g hP f).basePoints)),
      (∀ p, (F p).1 = Prod.map id intervalFlip (ballToCylinder (sphereUpturn.trans L) p.1)) ∧
        (∀ p, (J p).1 = p.1) ∧
        RelativeCohomologyOne.map F hF R.sphere.identityCylinder.omega =
          RelativeCohomologyOne.map J hJ (hL.couponTest g hP f).omega := by
  set Ω := sphereUpturn.trans L
  set T := (CouponBall.graph g).reverseWith (fun _ => ⟨R.ends, [], f⟩) (fun _ => rfl) fun _ => rfl
  have hT : T.image = (CouponBall.graph g).image :=
    EmbeddedRibbonGraph.image_reverseWith (T := CouponBall.graph g) _ _ _
  let G : Set unitBallDomain.Space := (T.image ∪ ballChart '' closedBall 0 1)ᶜ
  have hG : ∀ p : ↥G, unitBallDomain.val p.1 ≠ 0 := fun p =>
    (notMem_image_ballChart_iff.1 fun h => p.2 (Or.inr h)).1
  have hpts : ∀ p : ↥G,
      Prod.map id intervalFlip (ballToCylinder Ω p.1) ∈ R.sphere.verticalGraph.imageᶜ :=
    fun p hm => hL.turn_direction_notMem g (fun h => p.2 (Or.inl (hT ▸ h)))
      (R.sphere.mem_image_verticalGraph.1 hm :)
  let F : C(↥G, R.sphere.identityCylinder.Complement) :=
    ⟨fun p => ⟨Prod.map id intervalFlip (ballToCylinder Ω p.1), hpts p⟩,
      ((continuous_id.prodMap intervalFlip.continuous).comp
        ((continuousOn_ballToCylinder Ω).comp_continuous continuous_subtype_val hG)).subtype_mk _⟩
  let J : C(↥G, ↥T.imageᶜ) :=
    ⟨fun p => ⟨p.1, fun h => p.2 (Or.inl h)⟩, continuous_subtype_val.subtype_mk _⟩
  have hF : MapsTo F (Subtype.val ⁻¹' (hL.couponTest g hP f).basePoints)
      (Subtype.val ⁻¹' R.sphere.identityCylinder.basePoints) := by
    rintro p (⟨y, hy, e⟩ | ⟨y, -, -⟩)
    · refine Or.inl ⟨y, hy, ?_⟩
      refine (Eq.trans ?_ (congrArg (Prod.map id intervalFlip)
        ((congrArg (ballToCylinder Ω) e).symm.trans
          (hL.ballToCylinder_outCollar_eq (y, 0))).symm))
      exact Prod.ext rfl (intervalFlip.symm_apply_apply _).symm
    · exact isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) y
  let rc : C(↥T.imageᶜ, ↥(CouponBall.graph g).imageᶜ) :=
    (hL.couponBall g hP).reverseComplement (rev := fun _ => ⟨R.ends, [], f⟩) (fun _ => rfl)
      fun _ => rfl
  have hcomp : R.sphere.tubeProjection.comp F = (hL.projection g).comp (rc.comp J) :=
    ContinuousMap.ext fun p => Subtype.ext rfl
  have hrc : MapsTo rc (Subtype.val ⁻¹' (hL.couponTest g hP f).basePoints)
      (Subtype.val ⁻¹' (hL.couponBall g hP).basePoints) := fun _ h =>
    (hL.couponBall g hP).reverse_basePoints.subset h
  refine ⟨F, hF, J, fun _ h => h, fun _ => rfl, fun _ => rfl, ?_⟩
  exact (map_map_eq_of_comp_eq F (rc.comp J) R.sphere.tubeProjection (hL.projection g) hcomp hF
    (fun _ h => hrc h) R.sphere.mapsTo_tubeProjection (hL.mapsTo_projection g) R.sphere.omega).trans
      (RelativeCohomologyOne.map_map J (fun _ h => h) rc hrc (hL.couponBall g hP).omega).symm

/-- The identity cylinder of the row is cut into the test and the coupon ball. -/
theorem IsRayShift.isSphereCut_cutCylinder :
    IsSphereCut R.sphere.identityCylinder (hL.cutCylinder g hP f) cutChartIn cutChartOut
      (cutMap (sphereUpturn.trans L)) R.ends (radialPlace R.ends.length)
      (couponPicture ⟨R.ends, [], f⟩) (couponPicture ⟨[], R.ends, g⟩) where
  exterior :=
    { isClosed := isClosed_cutBalls
      weight := by show -(0 : ℤ) + 0 = 0; simp
      boundaryRelation := by
        have : Subsingleton (RealFirstCohomology R.sphere.surface.carrier) :=
          Neck.subsingleton_realFirstCohomology_sphere
        exact Submodule.ext fun p => by simp [Subsingleton.elim p 0]
      exists_collar := ⟨1, one_pos,
        fun q _ => ⟨inl_notMem_cutBalls.2 (collar_notMem _),
          (congrArg (Prod.map id intervalFlip) (hL.ballToCylinder_outCollar_eq q)).trans
            (Prod.ext rfl (intervalFlip.symm_apply_apply _))⟩,
        fun q _ => ⟨inr_notMem_cutBalls.2 (collar_notMem _), hL.ballToCylinder_outCollar_eq q⟩⟩
      isLocalDiffeomorphAt := fun _ hp => isLocalDiffeomorphAt_cutMap _ hp
      positive := fun _ hp => preservesOrientationAt_cutMap _ hL.positive_trans hp
      image_compl := image_compl_cutBalls _
      picture := hL.map_cutGraph g f
      exists_class := exists_class_sumThroughEmpty (hL.couponTest g hP f) (hL.couponBall g hP)
        (C := R.sphere.identityCylinder)
        (e₁ := Prod.map id intervalFlip ∘ ballToCylinder (sphereUpturn.trans L))
        (e₂ := ballToCylinder (sphereUpturn.trans L))
        (K₁ := ballChart '' closedBall 0 1) (K₂ := ballChart '' closedBall 0 1) cutBalls_eq
        (hL.exists_class_couponTest g hP f) (hL.exists_class_couponBall g hP) }
  chart₁ := isPositiveEmbedding_cutChartIn
  chart₂ := isPositiveEmbedding_inr (-unitBallDomain.orientation) isPositiveEmbedding_ballChart
  disjoint := Set.disjoint_left.2 fun _ ⟨_, _, h⟩ ⟨_, _, h'⟩ => Sum.inl_ne_inr (h.trans h'.symm)
  cap := ⟨Skein.center_mem_couponPicture _,
    fun _ _ hv _ hs => Skein.star_couponPicture _ hv hs, Skein.isRadialRow_couponPicture f⟩
  center_mem := Skein.center_mem_couponPicture _
  star _ _ hv _ hs := Skein.star_couponPicture _ hv hs
  ball₁ := restrict_cutGraph_in g f
  ball₂ := restrict_cutGraph_out g f
  turn _ hv := cutMap_sphereTurn _ hv
  eq_iff := eq_or_exists_of_cutMap_eq _

omit hL g hP f in
/-- The identity cylinder of the sphere of a row with a projective end is cut along a middle sphere
into a test and a state of the row, which show the given coupons in the balls. The collars are
adapted, the test is open and closed, and the images of the two charts in the cylinder are given by
the direction and the height. -/
theorem exists_isSphereCut_identityCylinder {L : UnitSphere 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ UnitSphere 2}
    (hL : R.IsRayShift L) (hP : ∃ e ∈ R.ends, Projective e.1)
    (f : CouponColour (UnrolledWeightModule r) R.ends [])
    (g : CouponColour (UnrolledWeightModule r) [] R.ends) :
    ∃ (A : DecoratedCobordism R.sphere (DecoratedSurface.empty r))
      (B : DecoratedCobordism (DecoratedSurface.empty r) R.sphere)
      (N : DecoratedCobordism R.sphere R.sphere) (φ₁ φ₂ : E3 → N.Carrier)
      (e : N.Carrier → R.sphere.identityCylinder.Carrier),
      IsSphereCut R.sphere.identityCylinder N φ₁ φ₂ e R.ends (radialPlace R.ends.length)
        (couponPicture ⟨R.ends, [], f⟩) (couponPicture ⟨[], R.ends, g⟩) ∧
      IsComposite A B N ∧ N.HasAdaptedCollar ∧ N.HasAdaptedInCollar ∧
      (∃ O : Set N.Carrier, IsClopen O ∧ (∀ y, N.bordism.inFace y ∈ O) ∧
        (∀ y, N.bordism.outFace y ∉ O) ∧ φ₁ '' closedBall 0 4 ⊆ O ∧
        Disjoint (φ₂ '' closedBall 0 4) O) ∧
      ∀ v, 1 / 2 ≤ ‖v‖ ^ 2 →
        ((e (φ₁ v)).1 = sphereUpturn.trans L (direction (mirror v)) ∧
          ((e (φ₁ v)).2 : ℝ) = 4 / (‖v‖ ^ 2 + 4)) ∧
        ((e (φ₂ v)).1 = sphereUpturn.trans L (direction v) ∧
          ((e (φ₂ v)).2 : ℝ) = ‖v‖ ^ 2 / (‖v‖ ^ 2 + 4)) := by
  refine ⟨hL.couponTest g hP f, hL.couponBall g hP, hL.cutCylinder g hP f, cutChartIn, cutChartOut,
    cutMap (sphereUpturn.trans L), hL.isSphereCut_cutCylinder g hP f,
    isComposite_sumThroughEmpty _ _, hL.hasAdaptedCollar_cutCylinder g hP f,
    hL.hasAdaptedInCollar_cutCylinder g hP f,
    ⟨range Sum.inl, isClopen_range_inl, fun y => ⟨_, rfl⟩, ?_, ?_, ?_⟩,
    fun v hv => ⟨cutMap_cutChartIn _ hv, cutMap_cutChartOut _ hv⟩⟩
  · rintro y ⟨z, hz⟩
    exact Sum.inl_ne_inr hz
  · rintro _ ⟨v, -, rfl⟩
    exact ⟨_, rfl⟩
  · exact Set.disjoint_left.2 fun _ ⟨v, _, h⟩ ⟨z, h'⟩ => Sum.inl_ne_inr (h'.trans h.symm)

end SphereRow

end Canon

end
