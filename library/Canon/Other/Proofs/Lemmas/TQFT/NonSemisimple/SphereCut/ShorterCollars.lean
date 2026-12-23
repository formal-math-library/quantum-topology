import Canon.Other.Proofs.Lemmas.TQFT.Bordism.BoundaryRelationEnds
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.CollarAvoiding
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Variation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Basic

/-!
# Shorter collars of a cut

A cobordism cut along a sphere and the cut cobordism have shorter collars that still correspond
and miss a given closed set of the interior of the first. Variations of a cobordism with other
collars give variations of the cobordism itself.

## Main results

* `Canon.DecoratedCobordism.IsSphereCut.exists_collars_avoiding`
* `Canon.DecoratedCobordism.IsVariation.exists_of_withCollars`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Canon.Manifold (halfLineCoord shrinkCoord halfLineCoord_shrinkCoord_lt)
open Skein (SpacePicture)

variable {r : ℕ} [r.AtLeastTwo] {S T : DecoratedSurface r}

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M N : DecoratedCobordism S T} {φ₁ φ₂ : E3 → N.Carrier} {e : N.Carrier → M.Carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}
  {P₁ P₂ : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}

private lemma boundaryRelation_withCollars (W : DecoratedCobordism S T)
    {cI : S.surface.Collar → W.Carrier} {cO : T.surface.Collar → W.Carrier}
    (h : W.bordism.AreCollars cI cO) :
    (W.withCollars h).bordism.boundaryRelation = W.bordism.boundaryRelation :=
  Bordism.boundaryRelation_eq_of_homeomorph (W := (W.withCollars h).bordism) (W' := W.bordism)
    (Homeomorph.refl _) h.inFace_eq h.outFace_eq

private lemma basePoints_withCollars (W : DecoratedCobordism S T)
    {cI : S.surface.Collar → W.Carrier} {cO : T.surface.Collar → W.Carrier}
    (h : W.bordism.AreCollars cI cO) : (W.withCollars h).basePoints = W.basePoints := by
  show _ ∪ _ = _
  rw [Bordism.inFace_withCollars h, Bordism.outFace_withCollars h]

/-- **Shorter collars of a cut.** A cobordism cut along a sphere and the cut cobordism have shorter
collars for which it is still cut and which miss a given closed set of the interior of the first;
adapted collars stay adapted. -/
theorem IsSphereCut.exists_collars_avoiding (h : M.IsSphereCut N φ₁ φ₂ e t x P₁ P₂)
    {A : Set M.Carrier} (hA : IsClosed A)
    (hAb : Disjoint A ((collarModel 2).boundary M.Carrier)) :
    ∃ (cI : S.surface.Collar → M.Carrier) (cO : T.surface.Collar → M.Carrier)
      (hc : M.bordism.AreCollars cI cO) (dI : S.surface.Collar → N.Carrier)
      (dO : T.surface.Collar → N.Carrier) (hd : N.bordism.AreCollars dI dO),
      (M.withCollars hc).IsSphereCut (N.withCollars hd) φ₁ φ₂ e t x P₁ P₂ ∧
      Disjoint A (range cI) ∧ Disjoint A (range cO) ∧
      (M.HasAdaptedCollar → (M.withCollars hc).HasAdaptedCollar) ∧
      (M.HasAdaptedInCollar → (M.withCollars hc).HasAdaptedInCollar) ∧
      (N.HasAdaptedCollar → (N.withCollars hd).HasAdaptedCollar) ∧
      (N.HasAdaptedInCollar → (N.withCollars hd).HasAdaptedInCollar) := by
  obtain ⟨ε, hε, hin, hout⟩ := h.exterior.exists_collar
  obtain ⟨a, ha, hI⟩ := M.bordism.exists_shrink_mapsTo
    M.bordism.isOpenEmbedding_inCollar.continuous hA
    fun z hz => disjoint_left.1 hAb hz (M.bordism.inFace_mem_boundary z)
  obtain ⟨b, hb, hO⟩ := M.bordism.exists_shrink_mapsTo
    M.bordism.isOpenEmbedding_outCollar.continuous hA
    fun z hz => disjoint_left.1 hAb hz (M.bordism.outFace_mem_boundary z)
  have ha' : 0 < min a ε := lt_min ha hε
  have hb' : 0 < min b ε := lt_min hb hε
  have hsmall : ∀ (c : ℝ) (hc : 0 < min c ε) (z : EuclideanHalfSpace 1),
      halfLineCoord (shrinkCoord (min c ε) z) < ε := fun c hc z =>
    (halfLineCoord_shrinkCoord_lt hc z).trans_le (min_le_right _ _)
  refine ⟨_, _, M.areCollars_shrink ha' hb', _, _, N.areCollars_shrink ha' hb',
    { exterior :=
        { isClosed := h.exterior.isClosed
          weight := h.exterior.weight
          boundaryRelation :=
            (N.boundaryRelation_withCollars _).trans
              (h.exterior.boundaryRelation.trans (M.boundaryRelation_withCollars _).symm)
          exists_collar := ⟨1, one_pos, fun q _ => hin (Prod.map id (shrinkCoord (min a ε)) q)
              (hsmall a ha' q.2),
            fun q _ => hout (Prod.map id (shrinkCoord (min b ε)) q) (hsmall b hb' q.2)⟩
          isLocalDiffeomorphAt := h.exterior.isLocalDiffeomorphAt
          positive := h.exterior.positive
          image_compl := h.exterior.image_compl
          picture := h.exterior.picture
          exists_class := ?_ }
      chart₁ := h.chart₁
      chart₂ := h.chart₂
      disjoint := h.disjoint
      cap := h.cap
      center_mem := h.center_mem
      star := h.star
      ball₁ := h.ball₁
      ball₂ := h.ball₂
      turn := h.turn
      eq_iff := h.eq_iff },
    disjoint_right.2 fun _ ⟨p, hp⟩ => hp ▸ hI (min a ε) ⟨ha', min_le_left _ _⟩ p,
    disjoint_right.2 fun _ ⟨p, hp⟩ => hp ▸ hO (min b ε) ⟨hb', min_le_left _ _⟩ p,
    fun hW => hW.withCollars_shrink ha' hb', fun hW => hW.withCollars_shrink ha' hb',
    fun hW => hW.withCollars_shrink ha' hb', fun hW => hW.withCollars_shrink ha' hb'⟩
  obtain ⟨f, hf, j, hj, hfe, hje, hcl⟩ := h.exterior.exists_class
  have hM := M.basePoints_withCollars (M.areCollars_shrink ha' hb')
  have hN := N.basePoints_withCollars (N.areCollars_shrink ha' hb')
  have hf' : MapsTo f (Subtype.val ⁻¹' (N.withCollars (N.areCollars_shrink ha' hb')).basePoints)
      (Subtype.val ⁻¹' (M.withCollars (M.areCollars_shrink ha' hb')).basePoints) := fun p hp => by
    rw [mem_preimage, hM]
    exact hf (show (p : N.Carrier) ∈ N.basePoints from hN ▸ hp)
  have hj' : MapsTo j (Subtype.val ⁻¹' (N.withCollars (N.areCollars_shrink ha' hb')).basePoints)
      (Subtype.val ⁻¹' (N.withCollars (N.areCollars_shrink ha' hb')).basePoints) := fun p hp => by
    rw [mem_preimage, hN]
    exact hj (show (p : N.Carrier) ∈ N.basePoints from hN ▸ hp)
  refine ⟨f, hf', j, hj', hfe, hje, ?_⟩
  have hsub : MapsTo (ContinuousMap.id ↥(N.graph.image ∪
        (φ₁ '' Metric.closedBall 0 1 ∪ φ₂ '' Metric.closedBall 0 1))ᶜ)
      (Subtype.val ⁻¹' (N.withCollars (N.areCollars_shrink ha' hb')).basePoints)
      (Subtype.val ⁻¹' N.basePoints) := fun p hp =>
    show (p : N.Carrier) ∈ N.basePoints from hN ▸ hp
  have e := congrArg (RelativeCohomologyOne.map (ContinuousMap.id _) hsub) hcl
  rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map] at e
  show RelativeCohomologyOne.map f hf' (RelativeCohomologyOne.map _ _ M.omega) =
    RelativeCohomologyOne.map j hj' (RelativeCohomologyOne.map _ _ N.omega)
  rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map]
  exact (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ => rfl) _ _ _).trans
    (e.trans (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ => rfl) _ _ _))

/-- A variation of a cobordism with other collars of the same boundary is, with the collars that
correspond to the first ones, a variation of the cobordism itself. -/
theorem IsVariation.exists_of_withCollars {cI : S.surface.Collar → M.Carrier}
    {cO : T.surface.Collar → M.Carrier} {hc : M.bordism.AreCollars cI cO}
    {M' : DecoratedCobordism S T}
    {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier} {K : Set M.Carrier}
    (h : (M.withCollars hc).IsVariation M' ψ K) :
    ∃ hd : M'.bordism.AreCollars (ψ.symm ∘ M.bordism.inCollar) (ψ.symm ∘ M.bordism.outCollar),
      M.IsVariation (M'.withCollars hd) ψ K := by
  have hd : M'.bordism.AreCollars (ψ.symm ∘ M.bordism.inCollar) (ψ.symm ∘ M.bordism.outCollar) :=
    { isOpenEmbedding_left :=
        ψ.symm.toHomeomorph.isOpenEmbedding.comp M.bordism.isOpenEmbedding_inCollar
      isOpenEmbedding_right :=
        ψ.symm.toHomeomorph.isOpenEmbedding.comp M.bordism.isOpenEmbedding_outCollar
      isLocalDiffeomorph_left := fun q => (M.bordism.isLocalDiffeomorph_inCollar q).comp
        (K := collarModel 2) (P := M'.Carrier) (ψ.symm.isLocalDiffeomorph _)
      isLocalDiffeomorph_right := fun q => (M.bordism.isLocalDiffeomorph_outCollar q).comp
        (K := collarModel 2) (P := M'.Carrier) (ψ.symm.isLocalDiffeomorph _)
      isOrientationPreserving := IsOrientationPreserving.comp
        (h.isOrientationPreserving.symm_diffeomorph) M.bordism.isOrientationPreserving_inCollar
        (ψ.symm.mdifferentiable (by simp))
        (M.bordism.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
      isOrientationReversing := IsOrientationPreserving.comp
        (fun p => preservesOrientationAt_neg_neg_iff.2
          (h.isOrientationPreserving.symm_diffeomorph p))
        M.bordism.isOrientationReversing_outCollar
        (ψ.symm.mdifferentiable (by simp))
        (M.bordism.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
      disjoint := Set.disjoint_left.2 fun _ ⟨p, hp⟩ ⟨q, hq⟩ => disjoint_left.1
        M.bordism.disjoint_collars ⟨p, rfl⟩ ⟨q, ψ.symm.injective (hq.trans hp.symm)⟩
      inFace_eq := fun x => ψ.symm_apply_eq.2 (show _ = ψ (M'.bordism.inFace x) from
        ((h.inFace x).trans (hc.inFace_eq x)).symm)
      outFace_eq := fun y => ψ.symm_apply_eq.2 (show _ = ψ (M'.bordism.outFace y) from
        ((h.outFace y).trans (hc.outFace_eq y)).symm) }
  have hbM := M.basePoints_withCollars hc
  have hbM' := M'.basePoints_withCollars hd
  obtain ⟨f, hf, j, hj, hψf, hje, hcl⟩ := h.exists_class
  have hsub : MapsTo (ContinuousMap.id ↥(M.graph.image ∪ K)ᶜ) (Subtype.val ⁻¹' M.basePoints)
      (Subtype.val ⁻¹' (M.withCollars hc).basePoints) := fun p hp =>
    show (p : M.Carrier) ∈ (M.withCollars hc).basePoints from hbM.symm ▸ hp
  refine ⟨hd, ⟨h.isOrientationPreserving, h.weight, fun p => ψ.apply_symm_apply _,
    fun p => ψ.apply_symm_apply _, h.picture, f, fun p hp => ?_, j, fun p hp => ?_, hψf, hje,
    ?_⟩⟩
  · rw [mem_preimage, hbM']
    exact hf (hsub hp)
  · rw [mem_preimage, ← hbM]
    exact hj (hsub hp)
  · have e := congrArg (RelativeCohomologyOne.map (ContinuousMap.id _) hsub) hcl
    rw [RelativeCohomologyOne.map_map, RelativeCohomologyOne.map_map] at e
    exact (RelativeCohomologyOne.map_map _ _ _ _ M'.omega).trans
      ((RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ => rfl) _ _ _).trans
        (e.trans ((RelativeCohomologyOne.map_map _ _ _ _ M.omega).trans
          (RelativeCohomologyOne.map_congr (ContinuousMap.ext fun _ => rfl) _ _ _))))

end Canon.DecoratedCobordism

end
