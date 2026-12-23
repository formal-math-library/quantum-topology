import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraphCoverCarried
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.AdaptedTransfer
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.RelabelIn
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Transport

/-!
# Adapted collars of relabelled and transported cobordisms

Adapted ends go along a diffeomorphism that carries graph to graph and collar to collar, with the
lines of the collar reparametrised, and
adapted collars stay adapted when a surface is relabelled.

## Main results

* `Canon.Bordism.HasAdaptedEnds.of_diffeomorph`
* `Canon.DecoratedCobordism.HasAdaptedCollar.relabelIn`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar.relabelIn`,
  `Canon.DecoratedCobordism.HasAdaptedCollar.relabel`
* `Canon.DecoratedCobordism.HasAdaptedCollar.transport`,
  `Canon.DecoratedCobordism.HasAdaptedInCollar.transport`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

namespace Bordism

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {X X' Y : ClosedOrientedManifold 2} {B : Bordism X Y} {B' : Bordism X' Y}
  {G : EmbeddedRibbonGraph κ Coupon (collarModel 2) B.carrier}
  {G' : EmbeddedRibbonGraph κ Coupon (collarModel 2) B'.carrier} {P : EndPoints κ Y}

/-- Adapted ends go along a diffeomorphism that takes what the graph covers to what the second
graph covers and the collar to the collar with its lines reparametrised. -/
theorem HasAdaptedEnds.of_diffeomorph (hB : B.HasAdaptedEnds G P)
    {Ψ : B.carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B'.carrier}
    (hc : ∀ y z', ∃ z, Ψ (B.outCollar (y, z)) = B'.outCollar (y, z') ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        (differential (collarModel 2) (collarModel 2) Ψ (B.outCollar (y, z))
          (differential (collarModel 2) (collarModel 2) B.outCollar (y, z) (v, w)) :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) B'.outCollar (y, z') (v, a • w))
    (hs : G.strandsAlong (collarModel 2) Ψ univ = G'.strandsAlong (collarModel 2) id univ)
    (hcp : G.couponsAlong Ψ = G'.couponsAlong id) : B'.HasAdaptedEnds G' P := by
  have hG : EmbeddedRibbonGraph.IsCarriedBy Ψ G G' :=
    EmbeddedRibbonGraph.isCarriedBy_of_strandsAlong_eq Ψ.contMDiff Ψ.injective
      (fun p ↦ (Ψ.mfderivToContinuousLinearEquiv (by simp) p).injective) hs hcp
  have hback : ∀ {p}, Ψ p ∈ range B'.outCollar → p ∈ range B.outCollar := by
    rintro p ⟨⟨y, z'⟩, hq⟩
    obtain ⟨z, hz, -⟩ := hc y z'
    exact ⟨_, Ψ.injective (hz.trans hq)⟩
  have hid : ∀ (x : B'.carrier) (w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)),
      (differential (collarModel 2) (collarModel 2) id x w :
        EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = w := fun x w ↦ by
    rw [differential, mfderiv_id]
    rfl
  -- a point of the second graph in the collar comes from one of the first
  have key : ∀ e, ∀ t ∈ G'.domain e, ∀ y z', G'.curve e t = B'.outCollar (y, z') →
      ∃ e₀, ∃ t₀ ∈ G.domain e₀, ∃ z, G.curve e₀ t₀ = B.outCollar (y, z) ∧
        G'.strandColour e = G.strandColour e₀ ∧ ((G'.band e t).2 :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
            differential (collarModel 2) (collarModel 2) Ψ (G.curve e₀ t₀) (G.band e₀ t₀).2 ∧
        (∃ b : ℝ, 0 < b ∧ (G'.velocity e t :
          EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) = b •
            differential (collarModel 2) (collarModel 2) Ψ (G.curve e₀ t₀) (G.velocity e₀ t₀)) ∧
        ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
          (differential (collarModel 2) (collarModel 2) Ψ (B.outCollar (y, z))
            (differential (collarModel 2) (collarModel 2) B.outCollar (y, z) (v, w)) :
              EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
            differential (collarModel 2) (collarModel 2) B'.outCollar (y, z') (v, a • w) := by
    intro e t ht y z' he
    obtain ⟨e₀, t₀, ht₀, -, hq⟩ := hs.symm.subset ⟨e, t, ht, mem_univ _, rfl⟩
    simp only [hid, id_eq, Prod.mk.injEq] at hq
    obtain ⟨hcol, hband, hray⟩ := hq
    obtain ⟨hproj, hvec⟩ := Bundle.TotalSpace.mk.injEq .. ▸ hband
    obtain ⟨z, hz, ha⟩ := hc y z'
    obtain ⟨b, hb, hv⟩ := hray.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
    refine ⟨e₀, t₀, ht₀, z, Ψ.injective (hproj.symm.trans (he.trans hz.symm)), hcol,
      (hid _ _).symm.trans (eq_of_heq hvec), ⟨b, hb, ?_⟩, ha⟩
    exact ((one_smul ℝ _).symm.trans hv.symm :)
  refine ⟨⟨B'.isOpenEmbedding_outCollar, B'.isLocalDiffeomorph_outCollar,
    B'.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl, fun j z' ↦ ?_,
    fun k p hp h ↦ ?_, fun l t h ↦ ?_, fun e t ht h ↦ ?_⟩, fun e t ht j z' h ↦ ?_⟩
  · obtain ⟨z, hz, -⟩ := hc (P.point j) z'
    rw [← hz, ← hG.image_eq]
    exact mem_image_of_mem Ψ (hB.line_mem j z)
  · obtain ⟨k₀, hk₀⟩ := hcp.symm.subset ⟨k, rfl⟩
    refine hB.coupon_notMem k₀ p hp (hback ?_)
    rwa [show Ψ (G.coupon k₀ p) = G'.coupon k p from congrFun (congrArg Prod.snd hk₀) ⟨p, hp⟩]
  · obtain ⟨eL, -, -, -, -, -, -, hL, -⟩ := hG.symm
    obtain ⟨ρ, F, hF, -⟩ := hL l
    refine hB.loop_notMem (eL l) (ρ.toFun t) (hback ?_)
    rwa [← hF.1 t (mem_univ t), Ψ.apply_symm_apply]
  · obtain ⟨⟨y, z'⟩, hq⟩ := h
    obtain ⟨e₀, t₀, ht₀, z, hz, hcol, -, ⟨b, hb, hv⟩, a, ha, hd⟩ := key e t ht y z' hq.symm
    obtain ⟨j, z₁, w, hline, hcol₀, hvel, hw⟩ := hB.strand e₀ t₀ ht₀ ⟨_, hz.symm⟩
    obtain ⟨rfl : y = P.point j, rfl : z = z₁⟩ := Prod.ext_iff.1
      (B.isOpenEmbedding_outCollar.injective (hz.symm.trans hline))
    refine ⟨j, z', (b * a) • w, hq.symm, hcol.trans hcol₀, hv.trans ?_, ?_⟩
    · rw [hvel, hz, hd]
      refine (map_smul (differential (collarModel 2) (collarModel 2) B'.outCollar _) b _).symm.trans
        (congrArg _ (Prod.ext (smul_zero b) (smul_smul b a w)))
    · show 0 < _ * ((b * a) * w 0)
      rw [mul_left_comm]
      exact mul_pos (mul_pos hb ha) hw
  · obtain ⟨e₀, t₀, ht₀, z, hz, -, hband, -, a, -, hd⟩ := key e t ht (P.point j) z' h
    rw [hband, hB.framing e₀ t₀ ht₀ j z hz, hz, hd, smul_zero]

end Bordism

namespace DecoratedCobordism

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}

/-- An adapted outgoing collar stays adapted when the incoming surface is relabelled. -/
theorem HasAdaptedCollar.relabelIn {M : DecoratedCobordism T U} (h : M.HasAdaptedCollar)
    (L : DecoratedSurface.Relabelling S T) : (M.relabelIn L).HasAdaptedCollar :=
  ⟨⟨h.isOpenEmbedding, h.isLocalDiffeomorph, h.isOrientationReversing, fun _ ↦ rfl, subset_rfl,
    h.line_mem, h.coupon_notMem, h.loop_notMem, h.strand⟩, h.framing⟩

/-- An adapted incoming collar stays adapted when the incoming surface is relabelled. -/
theorem HasAdaptedInCollar.relabelIn {M : DecoratedCobordism T U} (h : M.HasAdaptedInCollar)
    (L : DecoratedSurface.Relabelling S T) : (M.relabelIn L).HasAdaptedInCollar := by
  have hp : ∀ j, (T.point (L.pointEquiv j)).proj = L.toDiffeomorph (S.point j).proj := fun j ↦
    congrArg (fun q : TangentBundle (𝓡 2) T.surface.carrier ↦ q.proj) (L.point_eq j)
  have hv : ∀ j, T.strandVector (L.pointEquiv j) =
      differential (𝓡 2) (𝓡 2) L.toDiffeomorph (S.point j).proj (S.strandVector j) := fun j ↦ by
    show (if T.sign (L.pointEquiv j) then (1 : ℝ) else -1) •
      ((T.point (L.pointEquiv j)).2 : EuclideanSpace ℝ (Fin 2)) = _
    rw [L.sign_eq, congrArg (fun q : TangentBundle (𝓡 2) T.surface.carrier ↦
      (q.2 : EuclideanSpace ℝ (Fin 2))) (L.point_eq j)]
    exact (map_smul (differential (𝓡 2) (𝓡 2) L.toDiffeomorph (S.point j).proj) _ _).symm
  have hd : ∀ (y : S.surface.carrier) (z : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 2))
      (w : EuclideanSpace ℝ (Fin 1)),
      differential (collarModel 2) (collarModel 2) (M.relabelIn L).bordism.reverse.outCollar (y, z)
          (v, w) =
        differential (collarModel 2) (collarModel 2) M.bordism.reverse.outCollar
          (L.toDiffeomorph y, z) (differential (𝓡 2) (𝓡 2) L.toDiffeomorph y v, w) := by
    intro y z v w
    have hD := L.toDiffeomorph.mdifferentiable (by simp) y
    show mfderiv (collarModel 2) (collarModel 2)
      (M.bordism.inCollar ∘ Prod.map L.toDiffeomorph id) (y, z) (v, w) = _
    rw [mfderiv_comp (y, z) (M.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp) _)
      (hD.prodMap mdifferentiableAt_id), mfderiv_prodMap hD mdifferentiableAt_id, mfderiv_id]
    rfl
  refine ⟨⟨(M.relabelIn L).bordism.reverse.isOpenEmbedding_outCollar,
    (M.relabelIn L).bordism.reverse.isLocalDiffeomorph_outCollar,
    (M.relabelIn L).bordism.reverse.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl,
    fun j z ↦ ?_, fun k p hk hm ↦ h.coupon_notMem k p hk ?_, fun l t hm ↦ h.loop_notMem l t ?_,
    fun e t ht hm ↦ ?_⟩, fun e t ht j z he ↦ ?_⟩
  · show M.bordism.inCollar (L.toDiffeomorph (S.point j).proj, z) ∈ M.graph.image
    rw [← hp]
    exact h.line_mem (L.pointEquiv j) z
  · obtain ⟨q, hq⟩ := hm
    exact ⟨_, hq⟩
  · obtain ⟨q, hq⟩ := hm
    exact ⟨_, hq⟩
  · obtain ⟨q, hq⟩ := hm
    obtain ⟨i, z, w, hline, hcol, hvel, hw⟩ := h.strand e t ht ⟨_, hq⟩
    obtain ⟨j, rfl⟩ := L.pointEquiv.surjective i
    refine ⟨j, z, w, hline.trans ?_, hcol.trans (L.colour_eq j), hvel.trans ?_, ?_⟩
    · exact congrArg (fun y ↦ M.bordism.inCollar (y, z)) (hp j)
    · refine Eq.trans ?_ (hd _ z 0 w).symm
      rw [map_zero]
      exact congrArg (fun y ↦ differential (collarModel 2) (collarModel 2)
        M.bordism.reverse.outCollar (y, z) ((0 : EuclideanSpace ℝ (Fin 2)), w)) (hp j)
    · rw [show S.startPoints.starts j = T.startPoints.starts (L.pointEquiv j) from
        (congrArg (fun b ↦ !b) (L.sign_eq j)).symm]
      exact hw
  · have hline : M.graph.curve e t =
        M.bordism.reverse.outCollar (T.startPoints.point (L.pointEquiv j), z) :=
      he.trans (congrArg (fun y ↦ M.bordism.inCollar (y, z)) (hp j).symm)
    refine (h.framing e t ht _ z hline).trans (Eq.trans ?_ (hd _ z (S.strandVector j) 0).symm)
    show differential (collarModel 2) (collarModel 2) M.bordism.reverse.outCollar
      ((T.point (L.pointEquiv j)).proj, z) (T.strandVector (L.pointEquiv j), 0) = _
    rw [hv, hp]

/-- An adapted incoming collar stays adapted when the outgoing surface is relabelled. -/
theorem HasAdaptedInCollar.relabel {M : DecoratedCobordism S T} (h : M.HasAdaptedInCollar)
    (L : DecoratedSurface.Relabelling T U) : (M.relabel L).HasAdaptedInCollar :=
  ⟨⟨h.isOpenEmbedding, h.isLocalDiffeomorph, h.isOrientationReversing, fun _ ↦ rfl, subset_rfl,
    h.line_mem, h.coupon_notMem, h.loop_notMem, h.strand⟩, h.framing⟩

/-- An adapted outgoing collar stays adapted when the outgoing surface is relabelled. -/
theorem HasAdaptedCollar.relabel {M : DecoratedCobordism S T} (h : M.HasAdaptedCollar)
    (L : DecoratedSurface.Relabelling T U) : (M.relabel L).HasAdaptedCollar := by
  have hp : ∀ i, L.toDiffeomorph.symm (U.point (L.pointEquiv i)).proj = (T.point i).proj :=
    fun i ↦ (congrArg (fun q : TangentBundle (𝓡 2) U.surface.carrier ↦
      L.toDiffeomorph.symm q.proj) (L.point_eq i)).trans (L.toDiffeomorph.symm_apply_apply _)
  have hv : ∀ i, differential (𝓡 2) (𝓡 2) L.toDiffeomorph.symm
      (U.point (L.pointEquiv i)).proj (U.strandVector (L.pointEquiv i)) = T.strandVector i :=
    fun i ↦ by
    have hc := mfderiv_comp (T.point i).proj
      (L.toDiffeomorph.symm.mdifferentiable (by simp) _)
      (L.toDiffeomorph.mdifferentiable (by simp) (T.point i).proj)
    rw [show L.toDiffeomorph.symm ∘ L.toDiffeomorph = id from
      funext L.toDiffeomorph.symm_apply_apply, mfderiv_id] at hc
    show differential (𝓡 2) (𝓡 2) L.toDiffeomorph.symm (U.point (L.pointEquiv i)).proj
      ((if U.sign (L.pointEquiv i) then (1 : ℝ) else -1) •
        ((U.point (L.pointEquiv i)).2 : EuclideanSpace ℝ (Fin 2))) = _
    rw [L.sign_eq]
    refine (map_smul _ _ _).trans (congrArg _ ?_)
    rw [L.point_eq i]
    exact (DFunLike.congr_fun hc (T.point i).2).symm
  have hd : ∀ (y : U.surface.carrier) (z : EuclideanHalfSpace 1) (v : EuclideanSpace ℝ (Fin 2))
      (w : EuclideanSpace ℝ (Fin 1)),
      differential (collarModel 2) (collarModel 2) (M.relabel L).bordism.outCollar (y, z) (v, w) =
        differential (collarModel 2) (collarModel 2) M.bordism.outCollar
          (L.toDiffeomorph.symm y, z)
          (differential (𝓡 2) (𝓡 2) L.toDiffeomorph.symm y v, w) := by
    intro y z v w
    have hD := L.toDiffeomorph.symm.mdifferentiable (by simp) y
    show mfderiv (collarModel 2) (collarModel 2)
      (M.bordism.outCollar ∘ Prod.map L.toDiffeomorph.symm id) (y, z) (v, w) = _
    rw [mfderiv_comp (y, z) (M.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp) _)
      (hD.prodMap mdifferentiableAt_id), mfderiv_prodMap hD mdifferentiableAt_id, mfderiv_id]
    rfl
  refine ⟨⟨(M.relabel L).bordism.isOpenEmbedding_outCollar,
    (M.relabel L).bordism.isLocalDiffeomorph_outCollar,
    (M.relabel L).bordism.isOrientationReversing_outCollar, fun _ ↦ rfl, subset_rfl,
    fun j z ↦ ?_, fun k p hk hm ↦ h.coupon_notMem k p hk ?_, fun l t hm ↦ h.loop_notMem l t ?_,
    fun e t ht hm ↦ ?_⟩, fun e t ht j z he ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := L.pointEquiv.surjective j
    show M.bordism.outCollar (L.toDiffeomorph.symm (U.point (L.pointEquiv i)).proj, z) ∈
      M.graph.image
    rw [hp]
    exact h.line_mem i z
  · obtain ⟨q, hq⟩ := hm
    exact ⟨_, hq⟩
  · obtain ⟨q, hq⟩ := hm
    exact ⟨_, hq⟩
  · obtain ⟨q, hq⟩ := hm
    obtain ⟨i, z, w, hline, hcol, hvel, hw⟩ := h.strand e t ht ⟨_, hq⟩
    refine ⟨L.pointEquiv i, z, w, hline.trans ?_, hcol.trans (L.colour_eq i).symm,
      hvel.trans ?_, ?_⟩
    · exact congrArg (fun y ↦ M.bordism.outCollar (y, z)) (hp i).symm
    · refine Eq.trans ?_ (hd _ z 0 w).symm
      rw [map_zero]
      exact congrArg (fun y ↦ differential (collarModel 2) (collarModel 2)
        M.bordism.outCollar (y, z) ((0 : EuclideanSpace ℝ (Fin 2)), w)) (hp i).symm
    · show 0 < (if U.sign (L.pointEquiv i) then (1 : ℝ) else -1) * w 0
      rw [L.sign_eq]
      exact hw
  · obtain ⟨i, rfl⟩ := L.pointEquiv.surjective j
    have hline : M.graph.curve e t = M.bordism.outCollar ((T.point i).proj, z) :=
      he.trans (congrArg (fun y ↦ M.bordism.outCollar (y, z)) (hp i))
    refine (h.framing e t ht i z hline).trans
      (Eq.trans ?_ (hd _ z (U.strandVector (L.pointEquiv i)) 0).symm)
    show differential (collarModel 2) (collarModel 2) M.bordism.outCollar
      ((T.point i).proj, z) (T.strandVector i, 0) = _
    rw [hv, hp]

variable (V : DecoratedCobordism S T) {B : Bordism S.surface T.surface}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (collarModel 2) B.carrier}
  {Ψ : V.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ B.carrier}
  (ho : IsOrientationPreserving V.bordism.orientation B.orientation Ψ)
  (hin : ∀ x, Ψ (V.bordism.inFace x) = B.inFace x)
  (hout : ∀ y, Ψ (V.bordism.outFace y) = B.outFace y)
  (hG : EmbeddedRibbonGraph.IsCarriedBy Ψ V.graph G)
  (hs : V.graph.strandsAlong (collarModel 2) Ψ univ = G.strandsAlong (collarModel 2) id univ)
  (hcp : V.graph.couponsAlong Ψ = G.couponsAlong id)

variable {V} in
include hs hcp in
/-- An adapted outgoing collar that is carried to the collar stays adapted under transport. -/
theorem HasAdaptedCollar.transport (h : V.HasAdaptedCollar)
    (hc : ∀ y z', ∃ z, Ψ (V.bordism.outCollar (y, z)) = B.outCollar (y, z') ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        (differential (collarModel 2) (collarModel 2) Ψ (V.bordism.outCollar (y, z))
          (differential (collarModel 2) (collarModel 2) V.bordism.outCollar (y, z) (v, w)) :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) B.outCollar (y, z') (v, a • w)) :
    (V.transport ho hin hout hG).HasAdaptedCollar :=
  Bordism.HasAdaptedEnds.of_diffeomorph h hc hs hcp

variable {V} in
include hs hcp in
/-- An adapted incoming collar that is carried to the collar stays adapted under transport. -/
theorem HasAdaptedInCollar.transport (h : V.HasAdaptedInCollar)
    (hc : ∀ y z', ∃ z, Ψ (V.bordism.inCollar (y, z)) = B.inCollar (y, z') ∧
      ∃ a : ℝ, 0 < a ∧ ∀ (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 1)),
        (differential (collarModel 2) (collarModel 2) Ψ (V.bordism.inCollar (y, z))
          (differential (collarModel 2) (collarModel 2) V.bordism.inCollar (y, z) (v, w)) :
            EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) =
          differential (collarModel 2) (collarModel 2) B.inCollar (y, z') (v, a • w)) :
    (V.transport ho hin hout hG).HasAdaptedInCollar :=
  Bordism.HasAdaptedEnds.of_diffeomorph (B' := (V.transport ho hin hout hG).bordism.reverse) h hc
    hs hcp

end DecoratedCobordism

end Canon

end
