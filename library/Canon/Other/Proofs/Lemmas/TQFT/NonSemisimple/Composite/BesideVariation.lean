import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.CubeVariation
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.SphereCut.Beside

/-!
# Variations beside another cobordism

A variation of a decorated cobordism stays one beside a cobordism that it leaves alone, and so
does a family of cobordisms that show diagrams in one cube.

## Main results

* `Canon.DecoratedCobordism.IsVariation.disjointSum_left`
* `Canon.DecoratedCobordism.IsCubeFamily.disjointSum_left`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Skein (RibbonPicture SpacePicture IsPositiveEmbedding closedBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {A A' S T : DecoratedSurface r}

/-- A variation stays one beside a cobordism that it leaves alone. -/
theorem IsVariation.disjointSum_left {M M' : DecoratedCobordism S T}
    {ψ : M'.Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M.Carrier} {K : Set M.Carrier}
    (h : IsVariation M M' ψ K) (I : DecoratedCobordism A A') :
    IsVariation (I.disjointSum M) (I.disjointSum M')
      ((Diffeomorph.refl (collarModel 2) I.Carrier ∞).sumCongr ψ) (Sum.inr '' K) := by
  refine ⟨fun p ↦ ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact preservesOrientationAt_idSum (B := ∅) (fun q _ ↦ ψ.isLocalDiffeomorph q)
      (fun q _ ↦ h.isOrientationPreserving q) p fun ⟨_, hq, _⟩ ↦ hq
  · show I.weight + M'.weight = I.weight + M.weight
    rw [h.weight]
  · rintro ⟨y | y, z⟩
    exacts [rfl, congrArg Sum.inr (h.inCollar (y, z))]
  · rintro ⟨y | y, z⟩
    exacts [rfl, congrArg Sum.inr (h.outCollar (y, z))]
  · have hr : (Sum.inr : M.Carrier → I.Carrier ⊕ M.Carrier) ⁻¹' (Sum.inr '' K)ᶜ = Kᶜ := by
      rw [preimage_compl, preimage_image_eq _ Sum.inr_injective]
    have hd : MDifferentiable (collarModel 2) (collarModel 2)
        (Sum.map id ψ : I.Carrier ⊕ M'.Carrier → I.Carrier ⊕ M.Carrier) :=
      ((Diffeomorph.refl (collarModel 2) I.Carrier ∞).sumCongr ψ).mdifferentiable (by simp)
    show (((RibbonPicture.ofGraph (I.graph.disjointSum M'.graph)).map
        (Sum.map id ψ : I.Carrier ⊕ M'.Carrier → I.Carrier ⊕ M.Carrier) :
        RibbonPicture _ _ (collarModel 2) (I.Carrier ⊕ M.Carrier))).restrict
          (Sum.inr '' K : Set (I.Carrier ⊕ M.Carrier))ᶜ =
      (RibbonPicture.ofGraph (I.graph.disjointSum M.graph)).restrict
        (Sum.inr '' K : Set (I.Carrier ⊕ M.Carrier))ᶜ
    rw [ofGraph_disjointSum, ofGraph_disjointSum, RibbonPicture.map_union,
      RibbonPicture.map_map _ (fun x ↦ mdifferentiableAt_inl x) hd,
      RibbonPicture.map_map _ (fun x ↦ mdifferentiableAt_inr x) hd, RibbonPicture.restrict_union,
      RibbonPicture.restrict_union]
    refine congrArg₂ RibbonPicture.union rfl ?_
    show ((RibbonPicture.ofGraph M'.graph).map (Sum.inr ∘ ψ) :
        RibbonPicture _ _ (collarModel 2) (I.Carrier ⊕ M.Carrier)).restrict _ = _
    rw [← RibbonPicture.map_map _ (ψ.mdifferentiable (by simp))
        (fun x ↦ mdifferentiableAt_inr x), RibbonPicture.restrict_map Sum.inr,
      RibbonPicture.restrict_map Sum.inr,
      hr, h.picture]
  obtain ⟨f, hf, j, hj, hfψ, hjv, hω⟩ := h.exists_class
  obtain ⟨F, hF, J, hJ, hFv, hJv, hΩ⟩ := I.exists_class_disjointSum (M := M') (M' := M)
    (e := ψ.symm) (K := K)
    ⟨f, hf, j, hj, fun p ↦ ψ.injective ((hfψ p).trans (ψ.apply_symm_apply _).symm), hjv, hω⟩
  refine ⟨F, hF, J, hJ, fun p ↦ ?_, hJv, hΩ⟩
  rw [hFv p]
  rcases p.1 with y | q
  exacts [rfl, congrArg Sum.inr (ψ.apply_symm_apply q)]

variable {s t : List (TangleEnd (UnrolledWeightModule r))} {n : ℕ}
  {d : Fin n → SlicedTangle (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) s t}
  {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {M₀ : DecoratedCobordism S T} {M : Fin n → DecoratedCobordism S T}
  {ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier} {φ : E3 → M₀.Carrier}

/-- A family that shows diagrams in one cube stays one beside a cobordism that it leaves alone. -/
theorem IsCubeFamily.disjointSum_left (h : IsCubeFamily M₀ M ψ φ d δ x x' P)
    (I : DecoratedCobordism A A') :
    IsCubeFamily (I.disjointSum M₀) (fun i ↦ I.disjointSum (M i))
      (fun i ↦ (Diffeomorph.refl (collarModel 2) I.Carrier ∞).sumCongr (ψ i)) (Sum.inr ∘ φ) d δ
      x x' P := by
  refine ⟨isPositiveEmbedding_inr I.bordism.orientation h.isPositiveEmbedding, fun i ↦ ?_,
    fun i ↦ ?_⟩
  · exact (image_comp (Sum.inr : M₀.Carrier → I.Carrier ⊕ M₀.Carrier) φ closedBox).symm ▸
      (h.isVariation i).disjointSum_left I
  · refine (h.shows i).map ((h.isPositiveEmbedding_member i).2.1.mdifferentiable (by simp))
      Sum.inr_injective (fun x ↦ mdifferentiableAt_inr x)
      (Q := (RibbonPicture.ofGraph I.graph).map Sum.inl)
      ((ofGraph_disjointSum _ _).trans (Prod.ext (union_comm _ _) (union_comm _ _))) ?_
    rw [RibbonPicture.points_map, disjoint_left]
    rintro _ ⟨y, -, rfl⟩ ⟨v, -, he⟩
    exact Sum.inr_ne_inl he

end Canon.DecoratedCobordism

end
