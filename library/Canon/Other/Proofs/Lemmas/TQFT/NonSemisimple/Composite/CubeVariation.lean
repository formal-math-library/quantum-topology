import Canon.Other.Proofs.Lemmas.Skein.Homotopy.PositiveEmbedding
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Composite.Variation

/-!
# Cobordisms that show diagrams in one cube

Variations of a decorated cobordism in the cube of a chart that show sliced diagrams there. Glued
on either side to one cobordism with an adapted collar they are again such a family, in the chart
carried into the glued cobordism.

## Main definitions

* `Canon.DecoratedCobordism.IsCubeFamily`

## Main results

* `Canon.DecoratedCobordism.IsCubeFamily.exists_glued_left`
* `Canon.DecoratedCobordism.IsCubeFamily.exists_glued_right`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.DecoratedCobordism

open Skein (RibbonPicture SpacePicture ShowsInCube IsPositiveEmbedding closedBox)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {r : ℕ} [r.AtLeastTwo] {S T U : DecoratedSurface r}
  {s t : List (TangleEnd (UnrolledWeightModule r))} {n : ℕ}

/-- The cobordisms `M i` are variations of `M₀` in the cube of the positive chart `φ` and show the
diagrams `d i` there. -/
structure IsCubeFamily (M₀ : DecoratedCobordism S T) (M : Fin n → DecoratedCobordism S T)
    (ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier)
    (φ : E3 → M₀.Carrier)
    (d : Fin n → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s t)
    (δ : ℝ) (x : Fin s.length → ℝ) (x' : Fin t.length → ℝ)
    (P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))) :
    Prop where
  isPositiveEmbedding : IsPositiveEmbedding M₀.bordism.orientation φ
  isVariation : ∀ i, M₀.IsVariation (M i) (ψ i) (φ '' closedBox)
  shows : ∀ i, ShowsInCube ((ψ i).symm ∘ φ) (M i).graph (d i) δ x x' (P i)

namespace IsCubeFamily

variable {d : Fin n → SlicedTangle (UnrolledWeightModule r)
    (CouponColour (UnrolledWeightModule r)) s t}
  {δ : ℝ} {x : Fin s.length → ℝ} {x' : Fin t.length → ℝ}
  {P : Fin n → SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
  {M₀ : DecoratedCobordism S T} {M : Fin n → DecoratedCobordism S T}
  {ψ : ∀ i, (M i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ M₀.Carrier} {φ : E3 → M₀.Carrier}

/-- A positive chart of space misses the boundary. -/
lemma notMem_boundary {W : DecoratedCobordism S T} {χ : E3 → W.Carrier}
    (hχ : IsPositiveEmbedding W.bordism.orientation χ) (z : E3) :
    χ z ∉ (collarModel 2).boundary W.Carrier := fun hb ↦
  ((collarModel 2).isBoundaryPoint_iff_not_isInteriorPoint _).1 hb
    ((hχ.2.1.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv
      (hχ.bijective_mfderiv z).2 BoundarylessManifold.isInteriorPoint)

variable (h : IsCubeFamily M₀ M ψ φ d δ x x' P)
include h

lemma isClosed_cube : IsClosed (φ '' closedBox) :=
  ((Skein.isCompact_columnBox (-(1 + 0)) (1 + 0)).of_isClosed_subset
    (by simp only [Skein.closedBox, ofPred_forall]
        exact isClosed_iInter fun k ↦ isClosed_le (by fun_prop) continuous_const)
    (Skein.closedBox_subset_columnBox le_rfl)).image h.isPositiveEmbedding.1.continuous |>.isClosed

lemma isPositiveEmbedding_member (i : Fin n) :
    IsPositiveEmbedding (M i).bordism.orientation ((ψ i).symm ∘ φ) :=
  h.isPositiveEmbedding.comp (ψ i).symm.contMDiff (ψ i).symm.injective
    (h.isVariation i).isOrientationPreserving.symm_diffeomorph

/-- Collar gluings of the base and of the members to one cobordism after them form a family, in
the cube of the composite chart. -/
theorem glued_left {N : DecoratedCobordism T U} {C₀ : DecoratedCobordism S U}
    {α₀ : (M₀.bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C₀.Carrier}
    {C : Fin n → DecoratedCobordism S U}
    {α : ∀ i, ((M i).bordism.comp N.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (C i).Carrier}
    (g₀ : IsCollarGluing M₀ N C₀ α₀) (g : ∀ i, IsCollarGluing (M i) N (C i) (α i)) :
    ∃ Ψ : ∀ i, (C i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C₀.Carrier,
      IsCubeFamily C₀ C Ψ ((α₀ ∘ (M₀.bordism.gluing N.bordism).inl) ∘ φ) d δ x x' P := by
  have hK : ∀ y, M₀.bordism.outFace y ∉ φ '' closedBox := fun y ⟨z, _, hz⟩ ↦
    notMem_boundary h.isPositiveEmbedding z (hz ▸ M₀.bordism.outFace_mem_boundary y)
  choose Ψ hΨ hΨ₁ hΨ₂ using fun i ↦ (h.isVariation i).exists_glued (IsVariation.refl N ∅) g₀
    (g i) h.isClosed_cube isClosed_empty hK fun _ ↦ notMem_empty _
  refine ⟨Ψ, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact h.isPositiveEmbedding.comp (IsCollarGluing.contMDiff_left α₀)
      (α₀.injective.comp (M₀.bordism.gluing N.bordism).inl_injective)
      g₀.isOrientationPreserving_left
  · have := hΨ i
    rwa [image_empty, union_empty, ← image_comp] at this
  · rw [show (Ψ i).symm ∘ (α₀ ∘ (M₀.bordism.gluing N.bordism).inl) ∘ φ =
        (α i ∘ ((M i).bordism.gluing N.bordism).inl) ∘ (ψ i).symm ∘ φ from funext fun z ↦ by
      show (Ψ i).symm _ = _
      refine (Ψ i).injective (((Ψ i).apply_symm_apply _).trans ?_)
      refine Eq.trans ?_ (hΨ₁ i ((ψ i).symm (φ z))).symm
      rw [(ψ i).apply_symm_apply]
      rfl]
    refine (h.shows i).map ((h.isPositiveEmbedding_member i).2.1.mdifferentiable (by simp))
      ((α i).injective.comp ((M i).bordism.gluing N.bordism).inl_injective)
      ((IsCollarGluing.contMDiff_left (α i)).mdifferentiable (by simp)) (g i).ofGraph_eq
      (disjoint_left.2 fun w hw ⟨z, _, hz⟩ ↦ ?_)
    rw [RibbonPicture.points_map] at hw
    obtain ⟨q, -, rfl⟩ := hw
    obtain ⟨y, hy, -⟩ := eq_faces_of_eq
      ((α i).injective.comp ((M i).bordism.gluing N.bordism).inl_injective)
      ((α i).injective.comp ((M i).bordism.gluing N.bordism).inr_injective)
      (IsCollarGluing.range_inter (α i))
      (fun y ↦ congrArg (α i) (((M i).bordism.gluing N.bordism).inl_collar_zero y)) hz
    exact notMem_boundary (h.isPositiveEmbedding_member i) z
      (hy ▸ (M i).bordism.outFace_mem_boundary y)

/-- Glued to one test with an adapted incoming collar the members are again a family. -/
theorem exists_glued_left {N : DecoratedCobordism T U} (h₀ : M₀.HasAdaptedCollar)
    (hM : ∀ i, (M i).HasAdaptedCollar) (hN : N.HasAdaptedInCollar) :
    ∃ (C₀ : DecoratedCobordism S U) (C : Fin n → DecoratedCobordism S U)
      (Ψ : ∀ i, (C i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C₀.Carrier)
      (χ : E3 → C₀.Carrier),
      IsCubeFamily C₀ C Ψ χ d δ x x' P ∧
      (∀ i, IsComposite (M i) N (C i)) ∧
      (M₀.HasAdaptedInCollar → C₀.HasAdaptedInCollar) ∧
      ∀ i, (M i).HasAdaptedInCollar → (C i).HasAdaptedInCollar := by
  obtain ⟨C₀, α₀, g₀⟩ := exists_isCollarGluing M₀ N h₀ hN
  choose C α g using fun i ↦ exists_isCollarGluing (M i) N (hM i) hN
  obtain ⟨Ψ, hΨ⟩ := h.glued_left g₀ g
  exact ⟨C₀, C, Ψ, _, hΨ, fun i ↦ ⟨M i, N, C i, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
    isDiffeomorphic_refl _, (g i).isGluing⟩, g₀.hasAdaptedInCollar,
    fun i ↦ (g i).hasAdaptedInCollar⟩

/-- Collar gluings of one cobordism before the base and the members to these form a family, in
the cube of the composite chart. -/
theorem glued_right {W : DecoratedCobordism U S} {C₀ : DecoratedCobordism U T}
    {α₀ : (W.bordism.comp M₀.bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C₀.Carrier}
    {C : Fin n → DecoratedCobordism U T}
    {α : ∀ i, (W.bordism.comp (M i).bordism).carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
      (C i).Carrier}
    (g₀ : IsCollarGluing W M₀ C₀ α₀) (g : ∀ i, IsCollarGluing W (M i) (C i) (α i)) :
    ∃ Ψ : ∀ i, (C i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C₀.Carrier,
      IsCubeFamily C₀ C Ψ ((α₀ ∘ (W.bordism.gluing M₀.bordism).inr) ∘ φ) d δ x x' P := by
  have hK : ∀ y, M₀.bordism.inFace y ∉ φ '' closedBox := fun y ⟨z, _, hz⟩ ↦
    notMem_boundary h.isPositiveEmbedding z (hz ▸ M₀.bordism.inFace_mem_boundary y)
  choose Ψ hΨ hΨ₁ hΨ₂ using fun i ↦ (IsVariation.refl W ∅).exists_glued (h.isVariation i) g₀
    (g i) isClosed_empty h.isClosed_cube (fun _ ↦ notMem_empty _) hK
  refine ⟨Ψ, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · exact h.isPositiveEmbedding.comp (IsCollarGluing.contMDiff_right α₀)
      (α₀.injective.comp (W.bordism.gluing M₀.bordism).inr_injective)
      g₀.isOrientationPreserving_right
  · have := hΨ i
    rwa [image_empty, empty_union, ← image_comp] at this
  · rw [show (Ψ i).symm ∘ (α₀ ∘ (W.bordism.gluing M₀.bordism).inr) ∘ φ =
        (α i ∘ (W.bordism.gluing (M i).bordism).inr) ∘ (ψ i).symm ∘ φ from funext fun z ↦ by
      show (Ψ i).symm _ = _
      refine (Ψ i).injective (((Ψ i).apply_symm_apply _).trans ?_)
      refine Eq.trans ?_ (hΨ₂ i ((ψ i).symm (φ z))).symm
      rw [(ψ i).apply_symm_apply]
      rfl]
    refine (h.shows i).map ((h.isPositiveEmbedding_member i).2.1.mdifferentiable (by simp))
      ((α i).injective.comp (W.bordism.gluing (M i).bordism).inr_injective)
      ((IsCollarGluing.contMDiff_right (α i)).mdifferentiable (by simp))
      ((g i).ofGraph_eq.trans (Prod.ext (union_comm _ _) (union_comm _ _)))
      (disjoint_left.2 fun w hw ⟨z, _, hz⟩ ↦ ?_)
    rw [RibbonPicture.points_map] at hw
    obtain ⟨q, -, rfl⟩ := hw
    obtain ⟨y, -, hy⟩ := eq_faces_of_eq
      ((α i).injective.comp (W.bordism.gluing (M i).bordism).inl_injective)
      ((α i).injective.comp (W.bordism.gluing (M i).bordism).inr_injective)
      (IsCollarGluing.range_inter (α i))
      (fun y ↦ congrArg (α i) ((W.bordism.gluing (M i).bordism).inl_collar_zero y)) hz.symm
    exact notMem_boundary (h.isPositiveEmbedding_member i) z
      (hy ▸ (M i).bordism.inFace_mem_boundary y)

/-- Glued to one state with an adapted outgoing collar the members are again a family. -/
theorem exists_glued_right {W : DecoratedCobordism U S} (hW : W.HasAdaptedCollar)
    (h₀ : M₀.HasAdaptedInCollar) (hM : ∀ i, (M i).HasAdaptedInCollar) :
    ∃ (C₀ : DecoratedCobordism U T) (C : Fin n → DecoratedCobordism U T)
      (Ψ : ∀ i, (C i).Carrier ≃ₘ^∞⟮collarModel 2, collarModel 2⟯ C₀.Carrier)
      (χ : E3 → C₀.Carrier),
      IsCubeFamily C₀ C Ψ χ d δ x x' P ∧ ∀ i, IsComposite W (M i) (C i) := by
  obtain ⟨C₀, α₀, g₀⟩ := exists_isCollarGluing W M₀ hW h₀
  choose C α g using fun i ↦ exists_isCollarGluing W (M i) hW (hM i)
  obtain ⟨Ψ, hΨ⟩ := h.glued_right g₀ g
  exact ⟨C₀, C, Ψ, _, hΨ, fun i ↦ ⟨W, M i, C i, isDiffeomorphic_refl _, isDiffeomorphic_refl _,
    isDiffeomorphic_refl _, (g i).isGluing⟩⟩

end IsCubeFamily

end Canon.DecoratedCobordism

end
