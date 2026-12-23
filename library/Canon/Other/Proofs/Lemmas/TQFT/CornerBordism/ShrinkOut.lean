import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Shrink

/-!
# Shrinking the collars over the target

Shrinking the outgoing collar of a bordism changes it by an isomorphism, the identity map. For a
bordism with corners a small enough shrinking of the collar of the side over the target makes
bottom and top collars meet it all along the shrunk outgoing collars.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ} {X Y : ClosedOrientedManifold d}

/-- The bordism with its outgoing collar shrunk below height `δ`. -/
def Bordism.shrinkOut (W : Bordism X Y) {δ : ℝ} (hδ : 0 < δ) : Bordism X Y where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar
  outCollar := W.outCollar ∘ Prod.map id (shrinkCoord δ)
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrinkCoord hδ))
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar.comp
    ((Diffeomorph.refl (𝓡 d) Y.carrier ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hδ))
  isOrientationPreserving_inCollar := W.isOrientationPreserving_inCollar
  isOrientationReversing_outCollar := IsOrientationPreserving.comp (g := W.outCollar)
    (o' := Y.collarOrientation) W.isOrientationReversing_outCollar
    ((isOrientationPreserving_id _).prodMap (isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
    (W.isLocalDiffeomorph_outCollar.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
  disjoint_collars := W.disjoint_collars.mono_right (range_comp_subset_range _ _)
  boundary_eq := W.boundary_eq.trans
    (by rw [← image_zero_comp_shrink W.outCollar hδ])

/-- The identity map, from a bordism to the one with shrunk outgoing collar. -/
def Bordism.Iso.shrinkOut (W : Bordism X Y) {δ : ℝ} (hδ : 0 < δ) :
    Bordism.Iso W (W.shrinkOut hδ) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) W.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq _ := .rfl
  outCollar_eq y :=
    (Bordism.eventually_halfLineCoord_lt y (show 0 < δ / 8 by linarith)).mono fun p hp ↦
      congrArg (fun s ↦ W.outCollar (p.1, s)) (shrinkCoord_of_le hδ hp.le).symm

namespace CornerBordism

variable {W W' : Bordism X Y}

/-- The bordism with corners with the collar of the side over the target shrunk below `δ`. -/
def shrinkOut (M : CornerBordism W W') {δ : ℝ} (hδ : 0 < δ) :
    CornerBordism (W.shrinkOut hδ) (W'.shrinkOut hδ) where
  carrier := M.carrier
  orientation := M.orientation
  botCollar := M.botCollar
  topCollar := M.topCollar
  inSide := M.inSide
  outSide := M.outSide ∘ Prod.map id (shrinkCoord δ)
  isOpenEmbedding_botCollar := M.isOpenEmbedding_botCollar
  isOpenEmbedding_topCollar := M.isOpenEmbedding_topCollar
  isOpenEmbedding_inSide := M.isOpenEmbedding_inSide
  isOpenEmbedding_outSide := M.isOpenEmbedding_outSide.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrinkCoord hδ))
  isLocalDiffeomorph_botCollar := M.isLocalDiffeomorph_botCollar
  isLocalDiffeomorph_topCollar := M.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph_inSide := M.isLocalDiffeomorph_inSide
  isLocalDiffeomorph_outSide := M.isLocalDiffeomorph_outSide.comp
    ((Diffeomorph.refl (collarModel d) (Y.carrier × Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hδ))
  isOrientationPreserving_botCollar := M.isOrientationPreserving_botCollar
  isOrientationReversing_topCollar := M.isOrientationReversing_topCollar
  isOrientationReversing_inSide := M.isOrientationReversing_inSide
  isOrientationPreserving_outSide := IsOrientationPreserving.comp (g := M.outSide)
    (o' := Y.sideCollarOrientation) M.isOrientationPreserving_outSide
    ((isOrientationPreserving_id _).prodMap (isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
    (M.isLocalDiffeomorph_outSide.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
  disjoint_faces := M.disjoint_faces
  disjoint_sides := M.disjoint_sides.mono_right (range_comp_subset_range _ _)
  boundary_eq := M.boundary_eq.trans (by rw [← image_zero_comp_shrink M.outSide hδ]; rfl)
  botCollar_inCollar := M.botCollar_inCollar
  botCollar_outCollar y :=
    (((continuous_id.prodMap (isLocalDiffeomorph_shrinkCoord hδ).contMDiff.continuous).prodMap
      continuous_id).tendsto' ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1))
      ((y, 0), 0) (by simp [shrinkCoord_zero hδ])).eventually (M.botCollar_outCollar y)
  topCollar_inCollar := M.topCollar_inCollar
  topCollar_outCollar y :=
    (((continuous_id.prodMap (isLocalDiffeomorph_shrinkCoord hδ).contMDiff.continuous).prodMap
      continuous_id).tendsto' ((y, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1))
      ((y, 0), 0) (by simp [shrinkCoord_zero hδ])).eventually (M.topCollar_outCollar y)

/-- Shrinking the side reparametrises bottom and top by the identity map. -/
theorem isEquivalent_shrinkOut (M : CornerBordism W W') {δ : ℝ} (hδ : 0 < δ) :
    IsEquivalent (M.postcomp (Bordism.Iso.shrinkOut W' hδ))
      ((M.shrinkOut hδ).precomp (Bordism.Iso.shrinkOut W hδ)) :=
  ⟨Diffeomorph.refl (cornerModel d) M.carrier ∞, isOrientationPreserving_id _, fun _ ↦ .rfl,
    fun _ ↦ .rfl, fun _ ↦ .rfl,
    fun y ↦ (Bordism.eventually_halfLineCoord_lt y (show 0 < δ / 8 by linarith)).mono fun p hp ↦
      congrArg (fun s ↦ M.outSide (p.1, s)) (shrinkCoord_of_le hδ hp.le).symm⟩

/-- After enough shrinking the bottom and top meet the side over the target all along the
outgoing collars, and only there. -/
theorem exists_shrinkOut_compat (M : CornerBordism W W') :
    ∃ (δ : ℝ) (hδ : 0 < δ),
      (∀ p : Y.Collar, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
        M.botCollar ((W.shrinkOut hδ).outCollar q.1, q.2) =
          (M.shrinkOut hδ).outSide (cylinderCollarBot Y.carrier (q.1.1, q.2), q.1.2)) ∧
      (∀ p : Y.Collar, ∀ᶠ q : Y.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
        M.topCollar ((W'.shrinkOut hδ).outCollar q.1, q.2) =
          (M.shrinkOut hδ).outSide (cylinderCollarTop Y.carrier (q.1.1, q.2), q.1.2)) ∧
      (∀ w, w ∉ range (W.shrinkOut hδ).outCollar →
        M.botCollar (w, 0) ∉ (M.shrinkOut hδ).outSide '' {p | halfLineCoord p.2 ≤ 5}) ∧
      (∀ w, w ∉ range (W'.shrinkOut hδ).outCollar →
        M.topCollar (w, 0) ∉ (M.shrinkOut hδ).outSide '' {p | halfLineCoord p.2 ≤ 5}) := by
  obtain ⟨δ₁, hδ₁, e₁, m₁⟩ := exists_corner_width M.isOpenEmbedding_botCollar.continuous
    M.isOpenEmbedding_outSide.continuous M.isOpenEmbedding_outSide.injective
    W.isOpenEmbedding_outCollar (e := cylinderCollarBot Y.carrier) M.botCollar_outCollar
    fun _ a h ↦ ⟨a.1, (M.botCollar_eq_outSide (y := a.1) (u := a.2) h).2.symm⟩
  obtain ⟨δ₂, hδ₂, e₂, m₂⟩ := exists_corner_width M.isOpenEmbedding_topCollar.continuous
    M.isOpenEmbedding_outSide.continuous M.isOpenEmbedding_outSide.injective
    W'.isOpenEmbedding_outCollar (e := cylinderCollarTop Y.carrier) M.topCollar_outCollar
    fun _ a h ↦ ⟨a.1, (M.topCollar_eq_outSide (y := a.1) (u := a.2) h).2.symm⟩
  have hδ : 0 < min δ₁ δ₂ := lt_min hδ₁ hδ₂
  have h₁ : ∀ r, halfLineCoord (shrinkCoord (min δ₁ δ₂) r) < δ₁ := fun r ↦
    (halfLineCoord_shrinkCoord_lt hδ r).trans_le (min_le_left _ _)
  have h₂ : ∀ r, halfLineCoord (shrinkCoord (min δ₁ δ₂) r) < δ₂ := fun r ↦
    (halfLineCoord_shrinkCoord_lt hδ r).trans_le (min_le_right _ _)
  refine ⟨min δ₁ δ₂, hδ, fun p ↦ ?_, fun p ↦ ?_, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · exact (Bordism.eventually_halfLineCoord_lt p hδ₁).mono fun q hq ↦
      e₁ q.1.1 (shrinkCoord _ q.1.2) q.2 (h₁ _) hq
  · exact (Bordism.eventually_halfLineCoord_lt p hδ₂).mono fun q hq ↦
      e₂ q.1.1 (shrinkCoord _ q.1.2) q.2 (h₂ _) hq
  · rintro ⟨⟨⟨y, u⟩, r⟩, -, he⟩
    have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < δ₁ := by simpa using hδ₁
    obtain ⟨y', hy⟩ := m₁ w 0 (y, u) (shrinkCoord _ r) h0 (h₁ r) he.symm
    have he' : M.botCollar (W.outCollar (y', shrinkCoord _ r), 0) = M.botCollar (w, 0) :=
      (e₁ y' (shrinkCoord _ r) 0 (h₁ r) h0).trans
        ((congrArg (fun a ↦ M.outSide (a, shrinkCoord _ r)) hy).symm.trans he)
    exact hw ⟨(y', r), congrArg Prod.fst (M.isOpenEmbedding_botCollar.injective he')⟩
  · rintro ⟨⟨⟨y, u⟩, r⟩, -, he⟩
    have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < δ₂ := by simpa using hδ₂
    obtain ⟨y', hy⟩ := m₂ w 0 (y, u) (shrinkCoord _ r) h0 (h₂ r) he.symm
    have he' : M.topCollar (W'.outCollar (y', shrinkCoord _ r), 0) = M.topCollar (w, 0) :=
      (e₂ y' (shrinkCoord _ r) 0 (h₂ r) h0).trans
        ((congrArg (fun a ↦ M.outSide (a, shrinkCoord _ r)) hy).symm.trans he)
    exact hw ⟨(y', r), congrArg Prod.fst (M.isOpenEmbedding_topCollar.injective he')⟩

end CornerBordism

end Canon
