import Canon.Other.Proofs.Lemmas.Algebra.MaslovIndex
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedPush
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder

/-!
# The identity cylinder as a left unit

A decorated cobordism with an adapted incoming collar is glued from the identity cylinder of its
incoming surface and itself: it is pushed along the collar and the cylinder is laid upside down
into the part left free. So every decorated cobordism is a composite of the identity cylinder and
itself.

## Main results

* `Canon.DecoratedCobordism.HasAdaptedInCollar.isGluing_identityCylinder`;
* `Canon.DecoratedCobordism.isComposite_identityCylinder_left`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold CollarStretch

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} {W : DecoratedCobordism R S}

namespace HasAdaptedInCollar

/-- The cylinder upside down. -/
def tubeFlip (R : DecoratedSurface r) :
    R.Tube ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ R.Tube :=
  (Diffeomorph.refl (𝓡 2) R.surface.carrier ∞).prodCongr intervalFlip

lemma isOrientationReversing_tubeFlip (R : DecoratedSurface r) :
    IsOrientationReversing R.surface.cylinderOrientation R.surface.cylinderOrientation
      (tubeFlip R) := by
  show IsOrientationPreserving _ (-(R.surface.orientation.prod (ManifoldOrientation.Icc 0 1))) _
  rw [ManifoldOrientation.neg_prod_right]
  exact (isOrientationPreserving_id R.surface.orientation).prodMap
    isOrientationReversing_intervalFlip mdifferentiable_id
    (intervalFlip.mdifferentiable (by simp))

lemma tubeFlip_segment (x : R.surface.carrier) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tubeFlip R (x, segmentHeight b t) = (x, segmentHeight (!b) t) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  show (intervalFlip (segmentHeight b t) : ℝ) = _
  rw [coe_intervalFlip_apply, coe_segmentHeight _ ht, coe_segmentHeight _ ht]
  cases b <;> simp

lemma differential_tubeFlip_horizontal (p : R.Tube) (v : EuclideanSpace ℝ (Fin 2)) :
    (differential (collarModel 2) (collarModel 2) (tubeFlip R) p
      (v, (0 : EuclideanSpace ℝ (Fin 1))) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
        (v, 0) := by
  have h : HasMFDerivAt (collarModel 2) (collarModel 2) (tubeFlip R) p
      ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))).prod
        ((mfderiv (𝓡∂ 1) (𝓡∂ 1) intervalFlip p.2).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 1))))) :=
    (hasMFDerivAt_fst (I := 𝓡 2) (I' := 𝓡∂ 1) p).prodMk
      (HasMFDerivAt.comp (f := @Prod.snd R.surface.carrier (Icc (0 : ℝ) 1)) p
        (intervalFlip.mdifferentiable (by simp) p.2).hasMFDerivAt
        (hasMFDerivAt_snd (I := 𝓡 2) (I' := 𝓡∂ 1) p))
  rw [differential, h.mfderiv]
  exact Prod.ext rfl (map_zero (mfderiv (𝓡∂ 1) (𝓡∂ 1) intervalFlip p.2))

/-- The upside-down cylinder in the collar covers the lines below height one. -/
lemma strandsAlong_cylinderPart (W : DecoratedCobordism R S) :
    R.verticalGraph.strandsAlong (collarModel 2)
        (cylinderPart W.bordism.reverse.outCollar ∘ tubeFlip R) univ =
      {q | ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, W.bordism.reverse.lineData R.startPoints j
        (cylinderCoord (segmentHeight (R.startPoints.starts j) t)) = q} := by
  set B := W.bordism.reverse
  have hF := (tubeFlip R).mdifferentiable (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hP := B.contMDiff_cylinderPart.mdifferentiable (by simp)
  have key : ∀ (i : Fin R.numPoints) t, t ∈ Icc (0 : ℝ) 1 →
      ((R.verticalGraph.strandColour (Sum.inr i),
        ⟨(cylinderPart B.outCollar ∘ tubeFlip R) (R.verticalGraph.curve (Sum.inr i) t),
          differential (collarModel 2) (collarModel 2) (cylinderPart B.outCollar ∘ tubeFlip R)
            (R.verticalGraph.curve (Sum.inr i) t) (R.verticalGraph.band (Sum.inr i) t).2⟩,
        (fun a : ℝ ↦ a • differential (collarModel 2) (collarModel 2)
          (cylinderPart B.outCollar ∘ tubeFlip R) (R.verticalGraph.curve (Sum.inr i) t)
          (R.verticalGraph.velocity (Sum.inr i) t)) '' Ioi 0) :
        UnrolledWeightModule r × TangentBundle (collarModel 2) B.carrier ×
          Set Bordism.CollarVector) =
      B.lineData R.startPoints i (cylinderCoord (segmentHeight (!R.sign i) t)) := by
    intro i t ht
    refine Eq.trans ?_ (Bordism.cylinderData (B := B) (P := R.startPoints) i ht)
    have hp := tubeFlip_segment (R := R) (R.point i).proj (R.sign i) ht
    have hd : ∀ v : Bordism.CollarVector,
        differential (collarModel 2) (collarModel 2) (cylinderPart B.outCollar ∘ tubeFlip R)
          ((R.point i).proj, segmentHeight (R.sign i) t) v =
        differential (collarModel 2) (collarModel 2) (cylinderPart B.outCollar)
          ((R.point i).proj, segmentHeight (!R.sign i) t)
          (differential (collarModel 2) (collarModel 2) (tubeFlip R)
            ((R.point i).proj, segmentHeight (R.sign i) t) v) := fun v ↦ by
      rw [← hp]
      exact DFunLike.congr_fun (mfderiv_comp _ (hP _) (hF _)) v
    refine Prod.ext rfl (Prod.ext (Bundle.TotalSpace.ext (congrArg (cylinderPart B.outCollar) hp)
      (heq_of_eq
      ((hd _).trans (congrArg _ (differential_tubeFlip_horizontal _ _)))))
      (congrArg (fun v : Bordism.CollarVector ↦ (fun a : ℝ ↦ a • v) '' Ioi 0)
        ((hd _).trans (congrArg _ ?_))))
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Icc (0 : ℝ) 1) t :=
      (uniqueDiffOn_Icc one_pos t ht).uniqueMDiffWithinAt
    have hc : MDifferentiableWithinAt 𝓘(ℝ) (collarModel 2)
        (fun u ↦ ((R.point i).proj, segmentHeight (R.sign i) u)) (Icc 0 1) t :=
      mdifferentiableWithinAt_const.prodMk
        ((DecoratedSurface.contMDiffOn_segmentHeight _ t ht).mdifferentiableWithinAt (by simp))
    refine ((DFunLike.congr_fun (mfderiv_comp_mfderivWithin t (hF _) hc hu) (1 : ℝ)).symm.trans ?_)
    exact DFunLike.congr_fun (mfderivWithin_congr
      (f₁ := fun u ↦ tubeFlip R ((R.point i).proj, segmentHeight (R.sign i) u))
      (f := fun u ↦ ((R.point i).proj, segmentHeight (!R.sign i) u))
      (fun u hu' ↦ tubeFlip_segment _ _ hu') (tubeFlip_segment _ _ ht)) _
  ext q
  constructor
  · rintro ⟨l | i, t, ht, -, rfl⟩
    · exact Fin.elim0 l
    · exact ⟨i, t, ht, (key i t ht).symm⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨Sum.inr i, t, ht, mem_univ _, (key i t ht).symm⟩

variable (hW : W.HasAdaptedInCollar)
include hW

/-- A cobordism with an adapted incoming collar is glued from the identity cylinder and itself. -/
theorem isGluing_identityCylinder : IsGluing R.identityCylinder W W := by
  set B := W.bordism.reverse
  have hc : IsOpenEmbedding B.outCollar := hW.isOpenEmbedding
  have hout : ∀ y, push B.outCollar (W.bordism.outFace y) = W.bordism.outFace y := fun y ↦
    push_of_notMem fun h ↦ disjoint_left.1 W.bordism.disjoint_collars h ⟨(y, 0), rfl⟩
  have hbot : ∀ x, push B.outCollar (W.bordism.inFace x) =
      cylinderPart B.outCollar (x, 0) := fun x ↦ by
    show push B.outCollar (B.outCollar (x, 0)) = _
    rw [push_apply hc]
    show _ = B.outCollar (x, _)
    congr 2
    refine halfLineCoord_injective ?_
    rw [halfLineCoord_cylinderCoord, halfLineCoord_pushCoord, halfLineCoord_zero,
      stretch_of_le zero_le_one]
    simp
  have htop : ∀ x, cylinderPart B.outCollar (x, 1) = W.bordism.inFace x := fun x ↦ by
    show B.outCollar (x, _) = B.outCollar (x, 0)
    congr 2
    exact halfLineCoord_eq_zero.1 (by rw [halfLineCoord_cylinderCoord]; simp)
  have hflip : ∀ x (a : Icc (0 : ℝ) 1), tubeFlip R (x, a) = (x, intervalFlip a) := fun _ _ ↦ rfl
  have hflip₀ : ∀ x, tubeFlip R (x, 0) = (x, 1) := fun x ↦
    Prod.ext rfl (Subtype.ext (by rw [hflip, coe_intervalFlip_apply]; simp))
  have hflip₁ : ∀ x, tubeFlip R (x, 1) = (x, 0) := fun x ↦
    Prod.ext rfl (Subtype.ext (by rw [hflip, coe_intervalFlip_apply]; simp))
  have hr : range (cylinderPart B.outCollar ∘ tubeFlip R) = range (cylinderPart B.outCollar) :=
    (tubeFlip R).surjective.range_comp _
  have hoc : ∀ x, cylinderPart B.outCollar (tubeFlip R (R.identityBordism.outFace x)) =
      push B.outCollar (W.bordism.inFace x) := fun x ↦
    (congrArg (cylinderPart B.outCollar) ((congrArg (tubeFlip R)
      (R.identityBordism_outFace x)).trans (hflip₁ x))).trans (hbot x).symm
  have hic : ∀ x, cylinderPart B.outCollar (tubeFlip R (R.identityBordism.inFace x)) =
      W.bordism.inFace x := fun x ↦
    (congrArg (cylinderPart B.outCollar) ((congrArg (tubeFlip R)
      (R.identityBordism_inFace x)).trans (hflip₀ x))).trans (htop x)
  have himg : W.graph.image = cylinderPart B.outCollar ∘ tubeFlip R '' R.verticalGraph.image ∪
      push B.outCollar '' W.graph.image := by
    rw [union_comm, image_comp, show tubeFlip R '' R.verticalGraph.image =
      Prod.fst ⁻¹' range R.startPoints.point from Set.ext fun ⟨x, a⟩ ↦
        ⟨fun ⟨_, hq, e⟩ ↦ show x ∈ _ from congrArg Prod.fst e ▸ R.mem_image_verticalGraph.1 hq,
          fun h ↦ ⟨(x, intervalFlip a), R.mem_image_verticalGraph.2 h,
            (hflip _ _).trans (Prod.ext rfl (intervalFlip_intervalFlip _))⟩⟩]
    exact hW.image_eq_union
  have hsv : ∀ m ∈ W.basePoints, m ∈ range B.outCollar → m ∈ range B.outFace := by
    rintro _ (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩) hm
    · exact ⟨x, rfl⟩
    · exact absurd ⟨(y, 0), rfl⟩ (disjoint_left.1 W.bordism.disjoint_collars hm)
  obtain ⟨c, hid, hpush, hcyl⟩ := hW.exists_pushedClass hsv W.omega
  refine ⟨?_, cylinderPart B.outCollar ∘ tubeFlip R, push B.outCollar,
    ⟨B.contMDiff_cylinderPart.comp (tubeFlip R).contMDiff,
      (injective_cylinderPart hc).comp (tubeFlip R).injective, fun x ↦ ?_, ?_⟩,
    ⟨B.contMDiff_push, injective_push hc, B.injective_differential_push,
      isOrientationPreserving_neg_neg_iff.1 B.isOrientationPreserving_push⟩,
    ?_, ?_, fun y ↦ ?_, fun x ↦ ?_, hout, himg, ?_, ?_,
    RelativeCohomologyOne.map (ContinuousMap.id _) (fun p hp ↦ ?_) c,
    ⟨⟨fun p ↦ ⟨(cylinderPart B.outCollar ∘ tubeFlip R) p.1,
      fun h ↦ p.2 (R.mem_image_verticalGraph.2 (hW.mem_range_point h))⟩,
      ((B.contMDiff_cylinderPart.comp (tubeFlip R).contMDiff).continuous.comp
        continuous_subtype_val).subtype_mk _⟩, ?_, fun _ ↦ rfl, ?_⟩,
    ⟨⟨fun p ↦ ⟨push B.outCollar p.1, fun h ↦ p.2 (hW.push_mem_image_iff.1 h)⟩,
      (B.contMDiff_push.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_,
      fun _ ↦ rfl, ?_⟩, (RelativeCohomologyOne.map_map _ _ _ _ _).trans hid⟩
  · rw [show R.identityCylinder.bordism.pushLagrangian R.lagrangian = R.lagrangian from
      Bordism.pushLagrangian_cylinder_refl _ (isOrientationPreserving_id _) _,
      maslovIndex_self R.surface.cupForm_isAlt]
    show W.weight = 0 + W.weight - 0
    ring
  · refine (show ∀ x : R.Tube, Injective (differential (collarModel 2) (collarModel 2)
      (cylinderPart B.outCollar ∘ tubeFlip R) x) from fun x ↦ ?_) x
    rw [differential, mfderiv_comp x (B.contMDiff_cylinderPart.mdifferentiable (by simp) _)
      ((tubeFlip R).mdifferentiable (by simp) _)]
    exact (B.injective_differential_cylinderPart _).comp
      ((tubeFlip R).mfderivToContinuousLinearEquiv (by simp) x).injective
  · have h : IsOrientationPreserving (-R.surface.cylinderOrientation) W.bordism.orientation
        (cylinderPart B.outCollar) :=
      isOrientationPreserving_neg_neg_iff.1 (by
        rw [neg_neg]; exact B.isOrientationPreserving_cylinderPart)
    exact h.comp (isOrientationReversing_tubeFlip R)
      (B.contMDiff_cylinderPart.mdifferentiable (by simp))
      ((tubeFlip R).mdifferentiable (by simp))
  · exact (union_comm _ _).trans ((congrArg (range (push B.outCollar) ∪ ·) hr).trans
      (range_union hc))
  · refine ((inter_comm _ _).trans ((congrArg (range (push B.outCollar) ∩ ·) hr).trans
      (range_inter hc))).trans ?_
    exact (range_comp _ _).symm.trans ((congrArg range (funext fun x ↦ (hoc x).symm)).trans
      (range_comp (cylinderPart B.outCollar ∘ tubeFlip R) R.identityBordism.outFace))
  · exact hoc y
  · exact hic x
  · exact hW.couponsAlong_push.symm.trans
      (union_eq_right.2 (by rintro _ ⟨k, -⟩; exact Fin.elim0 k)).symm
  · exact hW.strandsAlong_eq_union.trans
      ((union_comm _ _).trans (congrArg (· ∪ _) (strandsAlong_cylinderPart W).symm))
  · rcases hp with h | ⟨_, ⟨y, hy, rfl⟩, he⟩
    · exact Or.inl h
    · refine Or.inr ⟨W.bordism.inFace y, Or.inl ⟨y, hy, rfl⟩, ?_⟩
      exact (hoc y).symm.trans he
  · rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · refine Or.inl (Or.inl ⟨x, hx, ?_⟩)
      exact (hic x).symm.trans (congrArg (cylinderPart B.outCollar ∘ tubeFlip R) e)
    · exact Or.inr ⟨_, ⟨x, hx, rfl⟩, congrArg (cylinderPart B.outCollar ∘ tubeFlip R) e⟩
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((hcyl _ _ (W.inPunctured.comp R.tubeProjection)
        (W.mapsTo_inPunctured.comp R.mapsTo_tubeProjection) fun p ↦ ⟨_, _, rfl, rfl⟩).trans ?_)
    exact (RelativeCohomologyOne.map_map _ _ _ _ _).symm.trans
      (congrArg _ W.map_inPunctured_omega)
  · rintro p (⟨x, hx, e⟩ | ⟨y, hy, e⟩)
    · refine Or.inr ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      exact (hoc x).trans (congrArg (push B.outCollar) e)
    · exact Or.inl (Or.inr ⟨y, hy, (hout y).symm.trans (congrArg (push B.outCollar) e)⟩)
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans (hpush _ _ fun _ ↦ rfl)

end HasAdaptedInCollar

/-- Every decorated cobordism is a composite of the identity cylinder and itself. -/
theorem isComposite_identityCylinder_left (W : DecoratedCobordism R S) :
    IsComposite R.identityCylinder W W :=
  let ⟨W', h, _, hW⟩ := W.exists_adaptedCollars
  ⟨R.identityCylinder, W', W', isDiffeomorphic_refl _, h, h,
    HasAdaptedInCollar.isGluing_identityCylinder hW⟩

end Canon.DecoratedCobordism

end
