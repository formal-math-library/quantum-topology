import Canon.Other.Proofs.Lemmas.Algebra.MaslovSum
import Canon.Other.Proofs.Lemmas.Manifold.RealFirstCohomologyFinite
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedPush
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.IdentityCylinder
import Canon.Other.Proofs.Lemmas.TQFT.WeightedCylinder

/-!
# The identity cylinder as a right unit

A decorated cobordism with an adapted collar is itself glued from itself and the identity cylinder
of its outgoing surface: it is pushed along the collar and the cylinder is laid into the part left
free. So every decorated cobordism is a composite of itself and the identity cylinder.

## Main results

* `Canon.DecoratedCobordism.HasAdaptedCollar.isGluing_identityCylinder`;
* `Canon.DecoratedCobordism.isComposite_identityCylinder`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold CollarStretch

variable {r : ℕ} [r.AtLeastTwo] {R S : DecoratedSurface r} {W : DecoratedCobordism R S}

namespace HasAdaptedCollar

variable (hW : W.HasAdaptedCollar)

omit hW in
/-- The identity cylinder laid into the collar covers the lines below height one. -/
lemma strandsAlong_cylinderPart :
    S.verticalGraph.strandsAlong (collarModel 2) (cylinderPart W.bordism.outCollar) univ =
      {q | ∃ j, ∃ t ∈ Icc (0 : ℝ) 1, W.bordism.lineData S.endPoints j
        (cylinderCoord (segmentHeight (S.sign j) t)) = q} := by
  ext q
  constructor
  · rintro ⟨l | i, t, ht, -, rfl⟩
    · exact Fin.elim0 l
    · exact ⟨i, t, ht, (Bordism.cylinderData (P := S.endPoints) i ht).symm⟩
  · rintro ⟨i, t, ht, rfl⟩
    exact ⟨Sum.inr i, t, ht, mem_univ _, (Bordism.cylinderData (P := S.endPoints) i ht).symm⟩

include hW

/-- A cobordism with an adapted collar is glued from itself and the identity cylinder. -/
theorem isGluing_identityCylinder : IsGluing W S.identityCylinder W := by
  have hc := hW.isOpenEmbedding
  have hin : ∀ x, push W.bordism.outCollar (W.bordism.inFace x) = W.bordism.inFace x := fun x ↦
    push_of_notMem fun h ↦ disjoint_left.1 W.bordism.disjoint_collars ⟨(x, 0), rfl⟩ h
  have hbot : ∀ y, push W.bordism.outCollar (W.bordism.outFace y) =
      cylinderPart W.bordism.outCollar (y, 0) := fun y ↦ by
    show push W.bordism.outCollar (W.bordism.outCollar (y, 0)) = _
    rw [push_apply hc]
    show _ = W.bordism.outCollar (y, _)
    congr 2
    refine halfLineCoord_injective ?_
    rw [halfLineCoord_cylinderCoord, halfLineCoord_pushCoord, halfLineCoord_zero,
      stretch_of_le zero_le_one]
    simp
  have htop : ∀ y, cylinderPart W.bordism.outCollar (y, 1) = W.bordism.outFace y := fun y ↦ by
    show W.bordism.outCollar (y, _) = W.bordism.outCollar (y, 0)
    congr 2
    exact halfLineCoord_eq_zero.1 (by rw [halfLineCoord_cylinderCoord]; simp)
  have himg : W.graph.image = push W.bordism.outCollar '' W.graph.image ∪
      cylinderPart W.bordism.outCollar '' S.verticalGraph.image := by
    rw [show S.verticalGraph.image = Prod.fst ⁻¹' range S.endPoints.point from
      Set.ext fun _ ↦ S.mem_image_verticalGraph]
    exact hW.image_eq_union
  have hsv : ∀ m ∈ W.basePoints, m ∈ range W.bordism.outCollar → m ∈ range W.bordism.outFace := by
    rintro _ (⟨x, -, rfl⟩ | ⟨y, -, rfl⟩) hm
    · exact absurd hm (disjoint_left.1 W.bordism.disjoint_collars ⟨(x, 0), rfl⟩)
    · exact ⟨y, rfl⟩
  obtain ⟨c, hid, hpush, hcyl⟩ := hW.exists_pushedClass hsv W.omega
  refine ⟨?_, push W.bordism.outCollar, cylinderPart W.bordism.outCollar,
    ⟨W.bordism.contMDiff_push, injective_push hc, W.bordism.injective_differential_push,
      W.bordism.isOrientationPreserving_push⟩,
    ⟨W.bordism.contMDiff_cylinderPart, injective_cylinderPart hc,
      W.bordism.injective_differential_cylinderPart,
      W.bordism.isOrientationPreserving_cylinderPart⟩,
    range_union hc, range_inter hc, fun y ↦ ?_, hin, fun y ↦ ?_, himg, ?_, ?_,
    RelativeCohomologyOne.map (ContinuousMap.id _) (fun p hp ↦ ?_) c,
    ⟨⟨fun p ↦ ⟨push W.bordism.outCollar p.1, fun h ↦ p.2 (hW.push_mem_image_iff.1 h)⟩,
      (W.bordism.contMDiff_push.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_,
      fun _ ↦ rfl, ?_⟩,
    ⟨⟨fun p ↦ ⟨cylinderPart W.bordism.outCollar p.1,
      fun h ↦ p.2 (S.mem_image_verticalGraph.2 (hW.mem_range_point h))⟩,
      (W.bordism.contMDiff_cylinderPart.continuous.comp continuous_subtype_val).subtype_mk _⟩, ?_,
      fun _ ↦ rfl, ?_⟩, (RelativeCohomologyOne.map_map _ _ _ _ _).trans hid⟩
  · rw [show S.identityCylinder.bordism.pullLagrangian S.lagrangian = S.lagrangian from
      Bordism.pullLagrangian_cylinder_refl _ (isOrientationPreserving_id _) _,
      maslovIndex_self_right S.surface.cupForm_isAlt]
    simp
  · rw [hbot, S.identityBordism_inFace]
  · show cylinderPart W.bordism.outCollar (S.identityBordism.outFace y) = _
    rw [S.identityBordism_outFace, htop]
  · rw [hW.couponsAlong_push]
    exact (union_eq_left.2 (by rintro _ ⟨k, -⟩; exact Fin.elim0 k)).symm
  · exact hW.strandsAlong_eq_union.trans (congrArg (_ ∪ ·) strandsAlong_cylinderPart.symm)
  · rcases hp with h | ⟨_, hb, he⟩
    exacts [Or.inl h, Or.inr ⟨_, Or.inr hb, he⟩]
  · rintro p (⟨x, hx, e⟩ | hb)
    · exact Or.inl (Or.inl ⟨x, hx, by show _ = push _ _; rw [← e, hin]⟩)
    · exact Or.inr ⟨_, hb, rfl⟩
  · exact (RelativeCohomologyOne.map_map _ _ _ _ _).trans (hpush _ _ fun _ ↦ rfl)
  · rintro p (⟨x, hx, e⟩ | ⟨x, hx, e⟩)
    · refine Or.inr ⟨_, ⟨x, hx, rfl⟩, ?_⟩
      show _ = cylinderPart _ p.1
      rw [← e, S.identityBordism_inFace, hbot]
    · refine Or.inl (Or.inr ⟨x, hx, ?_⟩)
      show _ = cylinderPart _ p.1
      rw [← e, S.identityBordism_outFace, htop]
  · refine (RelativeCohomologyOne.map_map _ _ _ _ _).trans
      ((hcyl _ _ (W.outPunctured.comp S.tubeProjection)
        (W.mapsTo_outPunctured.comp S.mapsTo_tubeProjection) fun p ↦ ⟨_, _, rfl, rfl⟩).trans ?_)
    exact (RelativeCohomologyOne.map_map _ _ _ _ _).symm.trans
      (congrArg _ W.map_outPunctured_omega)

end HasAdaptedCollar

/-- Every decorated cobordism is a composite of itself and the identity cylinder. -/
theorem isComposite_identityCylinder (W : DecoratedCobordism R S) :
    IsComposite W S.identityCylinder W :=
  let ⟨W', h, hW, _⟩ := W.exists_adaptedCollars
  ⟨W', S.identityCylinder, W', h, isDiffeomorphic_refl _, h, hW.isGluing_identityCylinder⟩

end Canon.DecoratedCobordism

end
