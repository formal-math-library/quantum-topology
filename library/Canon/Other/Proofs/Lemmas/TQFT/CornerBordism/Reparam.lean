import Canon.Other.Proofs.Lemmas.Manifold.Glue.Reparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Congr
import Canon.Other.Proofs.TQFT.CornerBordism.MappingCylinder

/-!
# Reparametrising the bottom or the top

A diffeomorphism relative to the boundary can be absorbed into the bottom or the top collar. A
vertical composite does not see whether the bordism in the middle is reparametrised in the first
or in the second factor.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon.CornerBordism

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d} {W₀ W W' W₁ W'' : Bordism X Y}

theorem image_zero_comp_prodMap {A B C : Type*} (e : A ≃ B) (f : B × EuclideanHalfSpace 1 → C) :
    (f ∘ Prod.map e id) '' {p : A × EuclideanHalfSpace 1 | p.2 = 0} = f '' {p | p.2 = 0} := by
  ext c
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨(e p.1, p.2), hp, h⟩,
    fun ⟨p, hp, h⟩ ↦ ⟨(e.symm p.1, p.2), hp, by simpa using h⟩⟩

/-- The bottom reparametrised by a diffeomorphism relative to the boundary. -/
def precomp (φ : Bordism.Iso W₀ W) (M : CornerBordism W W') : CornerBordism W₀ W' where
  carrier := M.carrier
  orientation := M.orientation
  botCollar := M.botCollar ∘ Prod.map φ.toDiffeomorph id
  topCollar := M.topCollar
  inSide := M.inSide
  outSide := M.outSide
  isOpenEmbedding_botCollar := M.isOpenEmbedding_botCollar.comp
    (φ.toDiffeomorph.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isOpenEmbedding_topCollar := M.isOpenEmbedding_topCollar
  isOpenEmbedding_inSide := M.isOpenEmbedding_inSide
  isOpenEmbedding_outSide := M.isOpenEmbedding_outSide
  isLocalDiffeomorph_botCollar := M.isLocalDiffeomorph_botCollar.comp
    (φ.toDiffeomorph.isLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)
  isLocalDiffeomorph_topCollar := M.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph_inSide := M.isLocalDiffeomorph_inSide
  isLocalDiffeomorph_outSide := M.isLocalDiffeomorph_outSide
  isOrientationPreserving_botCollar := M.isOrientationPreserving_botCollar.comp
    (φ.isOrientationPreserving.prodMap (isOrientationPreserving_id _)
      (φ.toDiffeomorph.mdifferentiable (by simp)) mdifferentiable_id)
    (M.isLocalDiffeomorph_botCollar.mdifferentiable (by simp))
    ((φ.toDiffeomorph.mdifferentiable (by simp)).prodMap mdifferentiable_id)
  isOrientationReversing_topCollar := M.isOrientationReversing_topCollar
  isOrientationReversing_inSide := M.isOrientationReversing_inSide
  isOrientationPreserving_outSide := M.isOrientationPreserving_outSide
  disjoint_faces := M.disjoint_faces.mono_left (range_comp_subset_range _ _)
  disjoint_sides := M.disjoint_sides
  boundary_eq := M.boundary_eq.trans
    (by rw [← image_zero_comp_prodMap φ.toDiffeomorph.toEquiv M.botCollar]; rfl)
  botCollar_inCollar x := by
    filter_upwards [M.botCollar_inCollar x, (continuous_fst.tendsto'
      ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) (x, 0) rfl).eventually
      (φ.inCollar_eq x)] with q h h'
    exact (congrArg (fun w ↦ M.botCollar (w, q.2)) h').trans h
  botCollar_outCollar y := by
    filter_upwards [M.botCollar_outCollar y, (continuous_fst.tendsto'
      ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) (y, 0) rfl).eventually
      (φ.outCollar_eq y)] with q h h'
    exact (congrArg (fun w ↦ M.botCollar (w, q.2)) h').trans h
  topCollar_inCollar := M.topCollar_inCollar
  topCollar_outCollar := M.topCollar_outCollar

/-- The top reparametrised by a diffeomorphism relative to the boundary. -/
def postcomp (M : CornerBordism W W') (ψ : Bordism.Iso W' W₁) : CornerBordism W W₁ where
  carrier := M.carrier
  orientation := M.orientation
  botCollar := M.botCollar
  topCollar := M.topCollar ∘ Prod.map ψ.toDiffeomorph.symm id
  inSide := M.inSide
  outSide := M.outSide
  isOpenEmbedding_botCollar := M.isOpenEmbedding_botCollar
  isOpenEmbedding_topCollar := M.isOpenEmbedding_topCollar.comp
    (ψ.toDiffeomorph.symm.toHomeomorph.isOpenEmbedding.prodMap IsOpenEmbedding.id)
  isOpenEmbedding_inSide := M.isOpenEmbedding_inSide
  isOpenEmbedding_outSide := M.isOpenEmbedding_outSide
  isLocalDiffeomorph_botCollar := M.isLocalDiffeomorph_botCollar
  isLocalDiffeomorph_topCollar := M.isLocalDiffeomorph_topCollar.comp
    (ψ.toDiffeomorph.symm.isLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph)
  isLocalDiffeomorph_inSide := M.isLocalDiffeomorph_inSide
  isLocalDiffeomorph_outSide := M.isLocalDiffeomorph_outSide
  isOrientationPreserving_botCollar := M.isOrientationPreserving_botCollar
  isOrientationReversing_topCollar := IsOrientationPreserving.comp
    M.isOrientationReversing_topCollar
    (ψ.isOrientationPreserving.symm_diffeomorph.prodMap (isOrientationPreserving_id _)
      (ψ.toDiffeomorph.symm.mdifferentiable (by simp)) mdifferentiable_id)
    (M.isLocalDiffeomorph_topCollar.mdifferentiable (by simp))
    ((ψ.toDiffeomorph.symm.mdifferentiable (by simp)).prodMap mdifferentiable_id)
  isOrientationReversing_inSide := M.isOrientationReversing_inSide
  isOrientationPreserving_outSide := M.isOrientationPreserving_outSide
  disjoint_faces := M.disjoint_faces.mono_right (range_comp_subset_range _ _)
  disjoint_sides := M.disjoint_sides
  boundary_eq := M.boundary_eq.trans
    (by rw [← image_zero_comp_prodMap ψ.toDiffeomorph.symm.toEquiv M.topCollar]; rfl)
  botCollar_inCollar := M.botCollar_inCollar
  botCollar_outCollar := M.botCollar_outCollar
  topCollar_inCollar x := by
    filter_upwards [M.topCollar_inCollar x, (continuous_fst.tendsto'
      ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) (x, 0) rfl).eventually
      (ψ.inCollar_symm x)] with q h h'
    exact (congrArg (fun w ↦ M.topCollar (w, q.2)) h').trans h
  topCollar_outCollar y := by
    filter_upwards [M.topCollar_outCollar y, (continuous_fst.tendsto'
      ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1)) (y, 0) rfl).eventually
      (ψ.outCollar_symm y)] with q h h'
    exact (congrArg (fun w ↦ M.topCollar (w, q.2)) h').trans h

theorem precomp_congr (φ : Bordism.Iso W₀ W) {M M' : CornerBordism W W'}
    (h : IsEquivalent M M') : IsEquivalent (M.precomp φ) (M'.precomp φ) := by
  obtain ⟨F, hF, hb, ht, hi, ho⟩ := h
  exact ⟨F, hF, fun w ↦ ((φ.toDiffeomorph.continuous.prodMap continuous_id).tendsto'
    (w, (0 : EuclideanHalfSpace 1)) (φ.toDiffeomorph w, 0) rfl).eventually
      (hb (φ.toDiffeomorph w)), ht, hi, ho⟩

theorem postcomp_congr (ψ : Bordism.Iso W' W₁) {M M' : CornerBordism W W'}
    (h : IsEquivalent M M') : IsEquivalent (M.postcomp ψ) (M'.postcomp ψ) := by
  obtain ⟨F, hF, hb, ht, hi, ho⟩ := h
  exact ⟨F, hF, hb, fun w ↦ ((ψ.toDiffeomorph.symm.continuous.prodMap continuous_id).tendsto'
    (w, (0 : EuclideanHalfSpace 1)) (ψ.toDiffeomorph.symm w, 0) rfl).eventually
      (ht (ψ.toDiffeomorph.symm w)), hi, ho⟩

/-- A mapping cylinder is an identity cylinder with its top reparametrised. -/
theorem mappingCylinder_eq_postcomp (φ : Bordism.Iso W W') :
    IsEquivalent (mappingCylinder_o φ) ((refl W).postcomp φ) :=
  ⟨Diffeomorph.refl _ _ _, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl⟩

/-- The bordism in the middle may be reparametrised in either factor. -/
theorem vcomp_postcomp_left (M : CornerBordism W W') (ψ : Bordism.Iso W' W₁)
    (N : CornerBordism W₁ W'') :
    IsEquivalent ((M.postcomp ψ).vcomp N) (M.vcomp (N.precomp ψ)) := by
  let G₀ := M.vgluing (N.precomp ψ)
  let G := (M.postcomp ψ).vgluing N
  have h : CollarGluing.IsReparam G₀ G ψ.toDiffeomorph :=
    ⟨fun p ↦ congrArg (fun w ↦ M.topCollar (w, p.2))
      (ψ.toDiffeomorph.symm_apply_apply p.1).symm, fun _ ↦ rfl⟩
  refine IsEquivalent.symm ⟨h.diffeomorph, h.isOrientationPreserving_diffeomorph
      (a₁ := M.isOrientationPreserving_vgluing₁ (N.precomp ψ))
      (a₂ := M.isOrientationReversing_vgluing₂ (N.precomp ψ))
      (b₁ := (M.postcomp ψ).isOrientationPreserving_vgluing₁ N)
      (b₂ := (M.postcomp ψ).isOrientationReversing_vgluing₂ N),
    fun w ↦ Eventually.of_forall fun _ ↦ rfl, fun w ↦ Eventually.of_forall fun _ ↦ rfl,
    fun a ↦ ?_, fun a ↦ ?_⟩
  · exact ((X.cylinderDouble.continuous.prodMap continuous_id).tendsto'
      (a, (0 : EuclideanHalfSpace 1)) (X.cylinderDouble a, 0) rfl).eventually
      ((inFace M (N.precomp ψ)).eventually_collar_eq (inFace (M.postcomp ψ) N)
        (F := h.diffeomorph) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)
  · exact ((Y.cylinderDouble.continuous.prodMap continuous_id).tendsto'
      (a, (0 : EuclideanHalfSpace 1)) (Y.cylinderDouble a, 0) rfl).eventually
      ((outFace M (N.precomp ψ)).eventually_collar_eq (outFace (M.postcomp ψ) N)
        (F := h.diffeomorph) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)

/-- Reparametrising the top of the second factor reparametrises the composite. -/
theorem vcomp_postcomp_right (M : CornerBordism W W') (N : CornerBordism W' W'')
    (ψ : Bordism.Iso W'' W₁) :
    IsEquivalent (M.vcomp (N.postcomp ψ)) ((M.vcomp N).postcomp ψ) := by
  let F : (M.vcomp (N.postcomp ψ)).carrier ≃ₘ^∞⟮cornerModel d, cornerModel d⟯
      ((M.vcomp N).postcomp ψ).carrier :=
    Diffeomorph.refl (cornerModel d) (M.vgluing N).Space ∞
  refine ⟨F, isOrientationPreserving_id _, fun _ ↦ .rfl, fun _ ↦ .rfl,
    fun a ↦ ?_, fun a ↦ ?_⟩
  · exact ((X.cylinderDouble.continuous.prodMap continuous_id).tendsto'
      (a, (0 : EuclideanHalfSpace 1)) (X.cylinderDouble a, 0) rfl).eventually
      ((inFace M (N.postcomp ψ)).eventually_collar_eq (inFace M N)
        (F := id) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)
  · exact ((Y.cylinderDouble.continuous.prodMap continuous_id).tendsto'
      (a, (0 : EuclideanHalfSpace 1)) (Y.cylinderDouble a, 0) rfl).eventually
      ((outFace M (N.postcomp ψ)).eventually_collar_eq (outFace M N)
        (F := id) (φ := id) (ψ := id) (fun _ ↦ rfl) (fun _ ↦ rfl)
        (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) (fun _ ↦ Eventually.of_forall fun _ ↦ rfl) _)

end Canon.CornerBordism
