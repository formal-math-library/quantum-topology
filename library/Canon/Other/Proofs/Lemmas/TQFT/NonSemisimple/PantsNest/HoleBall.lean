import Canon.Other.Proofs.Lemmas.Manifold.Radial.Time
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedLines
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.HolePiece
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsNest.UnitBands
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarArcBall
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PlanarComp
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.ScaledCollars
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SumThroughEmpty

/-!
# The ball in the right hole

The unit ball with the arc of the right hole, framed by the field of the arc, moved to the centre
of that hole, is a piece of the hole: near the sphere its collar is that of the hole read
backwards, and it is adapted since there the arc runs along the radii with the radius times the
vectors of the marked points as its field.

## Main results

* `Canon.RoundPants.exists_isHolePiece_holeBall`
-/

noncomputable section

open Set Function Filter Metric Topology Canon.Manifold
open scoped Manifold ContDiff Topology

namespace Canon.RoundPants

open DecoratedSurface (gradingSphere gradingColour gradingPoint)
open Skein (RibbonPicture RibbonPoint)
open Skein.RibbonExamples (framedPoint)
open HalfLineSum (scale halfLineCoord_scale)
open Bordism (endTime)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private theorem holeArc_sub (t : ℝ) :
    holeArc t - planePoint 2 0 = planePoint (4 / 5 * (t + step t - 1)) (3 / 5 * (1 - bend t)) := by
  rw [holeArc, sub_eq_add_neg, neg_planePoint, planePoint_add]
  simp

/-- Near its ends the arc runs along the radii of the marked points, and its field is their vectors
times the distance from the centre. -/
theorem holeArc_endTime (b : Fin 2) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (1 / 4)) :
    holeArc (endTime b u) - planePoint 2 0 = (1 - u) • markDir (![0, 2] b) ∧
      holeArcField (endTime b u) = (1 - u) • markVector (![0, 2] b) := by
  obtain ⟨h0, h1⟩ := hu
  rw [holeArc_sub, holeArcField_eq]
  fin_cases b
  · simp [endTime, bend_of_le (show u ≤ 3 / 10 by linarith),
      step_of_le (show u ≤ 3 / 10 by linarith),
      deriv_step_of_mem (t := u) (Or.inl (by linarith)), holeArcSpeed, speedZ, markDir, markVector,
      planeFraming_planePoint, smul_planePoint, planePoint_inj]
    constructor <;> constructor <;> ring
  · simp [endTime, bend_of_ge (show 7 / 10 ≤ 1 - u by linarith),
      step_of_ge (show 7 / 10 ≤ 1 - u by linarith),
      deriv_step_of_mem (t := 1 - u) (Or.inr (by linarith)), holeArcSpeed, speedZ, markDir,
      markVector, planeFraming_planePoint, smul_planePoint, planePoint_inj]
    constructor <;> constructor <;> ring

/-- A unit ball with one arc: the arc of the hole moved to the origin, with its field. -/
private theorem exists_ball (r : ℕ) [r.AtLeastTwo] :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0))
      (ι : X.Carrier → E3) (i : Fin X.graph.numEdges),
      X.IsUnitBall ∧ X.IsPlanarIn (closedBall 0 1) ι ∧
      (∀ y, ι (X.bordism.outFace y) = Subtype.val y) ∧
      (∀ p, ι (X.bordism.outCollar p) = RadialCollar.halfCollar 0 (-1) 1 p) ∧
      (∀ e : X.graph.Strand, e = Sum.inr i) ∧ X.graph.edgeColour i = gradingColour r 0 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ι (X.graph.curve (Sum.inr i) t) = holeArc t - planePoint 2 0 ∧
        differential (collarModel 2) (𝓡 3) ι (X.graph.curve (Sum.inr i) t)
          (X.graph.velocity (Sum.inr i) t) = deriv holeArc t ∧
        differential (collarModel 2) (𝓡 3) ι (X.graph.curve (Sum.inr i) t)
          (X.graph.band (Sum.inr i) t).2 = holeArcField t := by
  have hd : ∀ t, deriv (fun t ↦ holeArc t - planePoint 2 0) t = holeArcSpeed t := fun t ↦
    ((hasDerivAt_holeArc t).sub_const _).deriv
  have hb : bend 0 = 0 ∧ bend 1 = 0 := by
    constructor <;> simp [bend]
    norm_num
  obtain ⟨X, ι, i, hX, hpl, hout, hcol, hedge, hcolour, -, hcur⟩ :=
    BallArc.exists_isUnitBall_of_planarArc r (γ := fun t ↦ holeArc t - planePoint 2 0)
      (contDiff_holeArc.sub contDiff_const)
      (fun t ht e ↦ by
        have := (holeArcSpeed_sign ht).1
        rw [← hd t, e] at this
        simp at this)
      (fun s hs t ht h ↦ by
        have hs' : Monotone step := monotone_of_deriv_nonneg
          (fun x ↦ (hasDerivAt_step x).differentiableAt) deriv_step_nonneg
        have h0 := congrArg (fun v : E3 ↦ v 0) (sub_left_inj.1 h)
        simp [holeArc] at h0
        rcases lt_trichotomy s t with hst | hst | hst
        · linarith [hs' hst.le]
        · exact hst
        · linarith [hs' hst.le])
      (fun t _ ↦ by simp [holeArc_sub]) (fun t _ ↦ by rw [hd]; exact (holeArc_plane t).2.2)
      (fun t ht ↦ by
        have := (bend_mem ht).2
        simp [holeArc_sub]
        linarith)
      (fun t ht ↦ lt_of_not_ge fun h ↦ by
        rcases eq_end_of_norm (Ioo_subset_Icc_self ht) h with rfl | rfl
        · exact lt_irrefl _ ht.1
        · exact lt_irrefl _ ht.2)
      (by
        rw [BallArc.point_zero, holeArc_sub, hb.1]
        ext k
        fin_cases k <;> simp [planePoint]
        norm_num)
      (by
        rw [BallArc.point_one, holeArc_sub, hb.2]
        ext k
        fin_cases k <;> simp [planePoint])
      (by
        rw [hd, holeArc_sub, neg_planePoint]
        simp [holeArcSpeed, speedZ, hb.1, planePoint_inj]
        norm_num)
      (by
        rw [hd, holeArc_sub]
        simp [holeArcSpeed, speedZ, hb.2, planePoint_inj]
        norm_num)
      (w := fun t ↦ 8 / 5 * (1 - bend t))
      (contDiff_const.mul (contDiff_const.sub contDiff_bend))
      fun t ht ↦ by linarith [(bend_mem ht).2]
  refine ⟨X, ι, i, hX, hpl, hout, hcol, hedge, hcolour, fun t ht ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hcur t ht
  rw [hd] at h2 h3
  exact ⟨h1, h2.trans (hasDerivAt_holeArc t).deriv.symm, h3.trans (holeArcField_eq t).symm⟩

variable (r : ℕ) [r.AtLeastTwo]

/-- The ball in the right hole is a piece of that hole, drawn as the arc with its field. -/
theorem exists_isHolePiece_holeBall :
    ∃ (X : DecoratedCobordism (DecoratedSurface.empty r) (gradingSphere r 0))
      (j : X.Carrier → EuclideanSpace ℝ (Fin 3)),
      X.IsUnitBall ∧ IsHolePiece 2 (closedBall (planePoint 2 0) 1) X j ∧
      (RibbonPicture.ofGraph X.graph).map (fun q : X.Carrier ↦ j q) = holeArcPicture r := by
  obtain ⟨X, ι, i, hX, hpl, hout, hcol, hedge, hcolour, hcur⟩ := exists_ball r
  set hsc := X.bordism.areCollars_scale (show (0 : ℝ) < 1 / 4 by norm_num) with hscdef
  set X₁ := X.withCollars hsc
  have hpl₁ : X₁.IsPlanarIn (closedBall 0 1) ι := hpl.withCollars hsc
  have hcol₁ : ∀ p, ι (X₁.bordism.outCollar p) =
      RadialCollar.radius (-1) 1 (halfLineCoord p.2 / 4) • (Subtype.val p.1 : E3) := fun p ↦ by
    show ι (X.bordism.outCollar (p.1, scale (1 / 4) p.2)) = _
    refine (hcol _).trans ((zero_add _).trans ?_)
    show RadialCollar.radius (-1) 1 (halfLineCoord (scale (1 / 4) p.2)) •
      (Subtype.val p.1 : E3) = _
    rw [halfLineCoord_scale (by norm_num)]
    exact congrArg (fun x : ℝ ↦ RadialCollar.radius (-1) 1 x • (Subtype.val p.1 : E3)) (by ring)
  -- near the marked points the arc runs along the lines, with the pushed vectors as its field
  obtain ⟨η, hη, hend⟩ := X₁.hasGraphEnds.exists_shrink_straightEnds fun j k b e he hp ↦ by
    obtain rfl : k = i := Sum.inr_injective (hedge (Sum.inr k))
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    set m := (DecoratedSurface.gradingSlots 0).get j with hm
    have hy : (Subtype.val (((gradingSphere r 0).endPoints.point j : UnitSphere 2)) : E3) =
        markDir m := (markDir_eq m).symm
    have hyb : markDir m = markDir (![0, 2] b) := by
      have h := (holeArc_endTime b (u := 0) (by norm_num)).1
      rw [show endTime b 0 = ((b : ℕ) : ℝ) by fin_cases b <;> simp [endTime], sub_zero,
        one_smul] at h
      rw [← hy, ← h, ← (hcur _ hb).1]
      refine (hout _).symm.trans (congrArg ι (Eq.trans ?_ hp.symm))
      exact (congrFun (Bordism.outFace_withCollars hsc) _).symm
    have hmb : m = ![0, 2] b := by
      have h := congrArg (fun v : E3 ↦ v 0) hyb
      revert h
      generalize m = m'
      fin_cases m' <;> fin_cases b <;> simp [markDir] <;> norm_num
    obtain ⟨h₀, hh, h00, hh0, hev⟩ := RadialCollar.exists_contDiff_radius_eq (σ := -1) (a := 1)
      one_pos (by norm_num) (f := fun u : ℝ ↦ 1 - u) (contDiff_const.sub contDiff_id) (sub_zero 1)
      (by rw [deriv_const_sub, deriv_id'']; norm_num)
    refine ⟨fun u ↦ 4 * h₀ u, contDiff_const.mul hh, by simp [h00], ?_, ?_⟩
    · rw [deriv_const_mul _ (hh.differentiable (by simp) 0)]
      positivity
    have hnn : ∀ᶠ u in 𝓝[≥] (0 : ℝ), 0 ≤ h₀ u := by
      obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (nhdsWithin_le_nhds (s := Ici 0)
        ((hh.continuous_deriv (by simp)).continuousAt.eventually (eventually_gt_nhds hh0)))
      refine mem_of_superset (Icc_mem_nhdsGE hδ) fun u hu ↦ ?_
      exact h00 ▸ (strictMonoOn_of_deriv_pos (convex_Icc 0 δ) hh.continuous.continuousOn
        fun v hv ↦ hsub (interior_subset hv)).monotoneOn (left_mem_Icc.2 hδ.le) hu hu.1
    filter_upwards [nhdsWithin_le_nhds hev, Icc_mem_nhdsGE (show (0 : ℝ) < 1 / 4 by norm_num), hnn]
      with u hu hu' hu0
    have ht := Bordism.endTime_mem (b := b) (t := u) ⟨hu'.1, hu'.2.trans (by norm_num)⟩
    obtain ⟨harc, hfield⟩ := holeArc_endTime b hu'
    set y : UnitSphere 2 := (gradingSphere r 0).endPoints.point j
    set z := halfLineMk (4 * h₀ u) with hz
    have hzc : halfLineCoord z / 4 = h₀ u := by
      rw [hz, halfLineCoord_mk, max_eq_left (by linarith)]
      ring
    have hpt : X₁.graph.curve (Sum.inr k) (endTime b u) = X₁.bordism.outCollar (y, z) := by
      refine hpl₁.2.1 (((hcur _ ht).1.trans harc).trans ?_)
      rw [hcol₁, hzc, hu, hy, hmb]
    refine ⟨hpt, hpl₁.2.2.1 (X₁.graph.curve (Sum.inr k) (endTime b u)) ?_⟩
    refine ((hcur _ ht).2.2.trans hfield).trans ?_
    rw [hpt]
    have hs₁ : HasMFDerivAt (𝓡 2) (collarModel 2) (fun y' : UnitSphere 2 ↦ (y', z)) y
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod 0) :=
      (hasMFDerivAt_id _).prodMk (hasMFDerivAt_const _ _)
    have h₁ := ((hpl₁.1 _).mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      ((X₁.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _).hasMFDerivAt.comp y
        hs₁)
    have hU : ContMDiff (𝓡 2) (𝓡 3) ∞ (Subtype.val : UnitSphere 2 → E3) := by
      have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
      exact contMDiff_coe_sphere
    have h₂ : HasMFDerivAt (𝓡 2) (𝓡 3) (fun y' : UnitSphere 2 ↦ (1 - u) • (Subtype.val y' : E3)) y
        (((1 - u) • ContinuousLinearMap.id ℝ E3).comp (sphereIncl y)) :=
      ((1 - u) • ContinuousLinearMap.id ℝ E3).hasFDerivAt.hasMFDerivAt.comp y
        ((hU y).mdifferentiableAt (by simp)).hasMFDerivAt
    have he' : ι ∘ X₁.bordism.outCollar ∘ (fun y' : UnitSphere 2 ↦ (y', z)) =
        fun y' ↦ (1 - u) • (Subtype.val y' : E3) := funext fun y' ↦ by
      simp only [comp_apply, hcol₁, hzc, hu]
    refine Eq.trans ?_ (DFunLike.congr_fun (hasMFDerivAt_unique (h₁.congr_of_eventuallyEq
      (Eventually.of_forall fun y' ↦ (congrFun he' y').symm)) h₂)
        ((gradingSphere r 0).endPoints.vector j)).symm
    show _ = (1 - u) • sphereIncl y ((gradingSphere r 0).strandVector j)
    rw [← hmb, markVector_eq]
    exact congrArg ((1 - u) • ·) (map_smul (sphereIncl _) _ _).symm
  obtain ⟨hstr, hfr⟩ := hend η hη le_rfl
  set hsh := X₁.bordism.areCollars_shrink hη
  set X₂ := X₁.withCollars hsh
  set c : E3 := planePoint 2 0 with hc
  have hΘd : ∀ v : E3, fderiv ℝ (fun v ↦ c + v) v = ContinuousLinearMap.id ℝ E3 := fun v ↦
    ((hasFDerivAt_id v).const_add c).fderiv
  have hpl₂ := DecoratedCobordism.IsPlanarIn.comp (hpl₁.withCollars hsh) (Θ := fun v : E3 ↦ c + v)
    (fun v _ ↦ contDiffAt_const.add contDiffAt_id) (fun v _ w _ h ↦ add_left_cancel h)
    (fun v _ ↦ by rw [hΘd]; exact injective_id)
    (fun v _ ↦ by
      show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
      rw [preservesOrientation_self_iff_det_pos]
      show 0 < LinearMap.det (differential (𝓡 3) (𝓡 3) (fun v ↦ c + v) v).toLinearMap
      rw [differential, mfderiv_eq_fderiv, hΘd]
      simp)
    (fun v _ h1 h2 ↦ ⟨by simp [hc, h1], by simpa [hc] using h2, fun w _ ↦ by simp [hΘd]⟩)
    (fun v _ h ↦ by simpa [hc] using h)
  rw [show (fun v : E3 ↦ c + v) '' closedBall 0 1 = closedBall c 1 by
    rw [image_add_left, preimage_add_closedBall]; simp] at hpl₂
  refine ⟨X₂, fun q ↦ c + ι q, (hX.withCollars hsc).withCollars hsh, ?_, ?_⟩
  · refine ⟨hpl₂, hX.2.1,
      ⟨⟨hstr.isOpenEmbedding, hstr.isLocalDiffeomorph, hstr.isOrientationReversing, fun _ ↦ rfl,
        subset_rfl, hstr.line_mem, hstr.coupon_notMem, hstr.loop_notMem, hstr.strand⟩, hfr⟩,
      X₂.hasAdaptedInCollar_of_empty, subset_rfl, fun p hp ↦ ?_, fun y ↦ ?_, ?_⟩
    · have hp' : ‖ι p‖ = 1 := by simpa [hc] using hp
      refine ⟨⟨ι p, by simpa using hp'⟩, hpl.2.1 ?_⟩
      exact ((congrArg ι (congrFun (Bordism.outFace_withCollars hsh) _)).trans
        ((congrArg ι (congrFun (Bordism.outFace_withCollars hsc) ⟨ι p, by simpa using hp'⟩)).trans
          (hout ⟨ι p, by simpa using hp'⟩))).symm
    · filter_upwards [eventually_halfLineCoord_lt y,
        (continuous_halfLineCoord.comp continuous_snd).continuousAt.eventually
          (Iio_mem_nhds (show halfLineCoord (0 : EuclideanHalfSpace 1) < η / 8 by
            simpa [halfLineCoord_zero] using hη))] with p hp hp'
      show c + ι (X₁.bordism.outCollar (p.1, shrinkCoord η p.2)) = c + _
      have hu := halfLineCoord_nonneg p.2
      have hp₁ : halfLineCoord p.2 < 1 / 16 := hp
      have hp₂ : halfLineCoord p.2 < η / 8 := hp'
      rw [hcol₁, shrinkCoord_of_le hη hp₂.le, RadialCollar.radius, one_mul,
        collarProfile_of_le (by linarith), radius_neg (by linarith)]
      congr 3
      ring
    · rw [show closedBall c (1 : ℝ) ∩ {v | v 2 ≤ 0} =
        closedBall c (1 : ℝ) ∩ {v | EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) v ≤ 0} from rfl]
      exact ((convex_closedBall c 1).inter
        (convex_halfSpace_le (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).isLinear 0)).isPathConnected
          ⟨c, mem_closedBall_self zero_le_one, by simp [hc]⟩
  · have hι : ∀ x, differential (collarModel 2) (𝓡 3) (fun q : X.Carrier ↦ c + ι q) x =
        differential (collarModel 2) (𝓡 3) ι x := fun x ↦ by
      have h : HasMFDerivAt (collarModel 2) (𝓡 3) (fun q : X.Carrier ↦ c + ι q) x _ :=
        ((hasFDerivAt_id (ι x)).const_add c).hasMFDerivAt.comp x
          ((hpl.1 x).mdifferentiableAt (by simp)).hasMFDerivAt
      exact h.mfderiv.trans (ContinuousLinearMap.id_comp _)
    have key : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a : ℝ,
        ((tangentMap (collarModel 2) (𝓡 3) (fun q : X.Carrier ↦ c + ι q)
            (X.graph.band (Sum.inr i) t),
          tangentMap (collarModel 2) (𝓡 3) (fun q : X.Carrier ↦ c + ι q)
            (⟨X.graph.curve (Sum.inr i) t, a • X.graph.velocity (Sum.inr i) t⟩ :
              TangentBundle (collarModel 2) X.Carrier),
          X.graph.edgeColour i) : RibbonPoint (UnrolledWeightModule r) (𝓡 3) E3) =
        (framedPoint (holeArc t) (holeArcField t), framedPoint (holeArc t) (a • deriv holeArc t),
          gradingColour r 0 0) := fun t ht a ↦ by
      obtain ⟨h1, h2, h3⟩ := hcur t ht
      have hp : c + ι (X.graph.curve (Sum.inr i) t) = holeArc t := by
        rw [h1, add_sub_cancel]
      refine Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq ?_))
        (Prod.ext (Bundle.TotalSpace.ext hp (heq_of_eq ?_)) hcolour)
      · exact (DFunLike.congr_fun (hι _) _).trans h3
      · exact (DFunLike.congr_fun (hι _) _).trans
          ((map_smul (differential (collarModel 2) (𝓡 3) ι _) a _).trans (congrArg (a • ·) h2))
    refine Prod.ext (Set.ext fun d ↦ ⟨?_, ?_⟩) ?_
    · rintro ⟨_, ⟨e, t, ht, a, ha, rfl⟩, rfl⟩
      obtain rfl : e = Sum.inr i := hedge e
      exact ⟨t, ht, a, ha, key t ht a⟩
    · rintro ⟨t, ht, a, ha, rfl⟩
      exact ⟨_, ⟨Sum.inr i, t, ht, a, ha, rfl⟩, key t ht a⟩
    · have : IsEmpty (Fin X.graph.numCoupons) := by rw [hX.2.2.2.1]; infer_instance
      exact (congrArg _ (range_eq_empty _)).trans (image_empty _)

end Canon.RoundPants

end
