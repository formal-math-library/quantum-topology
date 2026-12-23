import Canon.Other.Proofs.Lemmas.Manifold.GlueProd.Orientation
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.Reparam
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.VerticalUnit

/-!
# Shrinking the collars over the source

Shrinking the incoming collar of a bordism changes it by an isomorphism, the identity map. For a
bordism with corners a small enough shrinking of the collar of the side over the source makes
bottom and top collars meet it all along the shrunk incoming collars.
-/

open scoped Manifold ContDiff Topology
open Set Filter Topology Function

noncomputable section

namespace Canon

open Canon.Manifold

variable {d : ℕ}

namespace Manifold

/-- The shrinking of a half line as an open embedding. -/
theorem isOpenEmbedding_shrinkCoord {δ : ℝ} (hδ : 0 < δ) : IsOpenEmbedding (shrinkCoord δ) :=
  IsLocalDiffeomorph.isOpenEmbedding (isLocalDiffeomorph_shrinkCoord hδ)
    (shrinkCoord_injective hδ)

/-- A shrunk collar and the collar have the same zero section. -/
theorem image_zero_comp_shrink {A B : Type*} (c : A × EuclideanHalfSpace 1 → B) {δ : ℝ}
    (hδ : 0 < δ) :
    (c ∘ Prod.map id (shrinkCoord δ)) '' {p | p.2 = 0} = c '' {p | p.2 = 0} := by
  refine Subset.antisymm ?_ ?_ <;> rintro _ ⟨⟨a, s⟩, (rfl : s = 0), rfl⟩ <;>
    exact ⟨(a, 0), rfl, by simp [shrinkCoord_zero hδ]⟩

end Manifold

variable {X Y : ClosedOrientedManifold d}

/-- The bordism with its incoming collar shrunk below height `δ`. -/
def Bordism.shrinkIn (W : Bordism X Y) {δ : ℝ} (hδ : 0 < δ) : Bordism X Y where
  carrier := W.carrier
  orientation := W.orientation
  inCollar := W.inCollar ∘ Prod.map id (shrinkCoord δ)
  outCollar := W.outCollar
  isOpenEmbedding_inCollar := W.isOpenEmbedding_inCollar.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrinkCoord hδ))
  isOpenEmbedding_outCollar := W.isOpenEmbedding_outCollar
  isLocalDiffeomorph_inCollar := W.isLocalDiffeomorph_inCollar.comp
    ((Diffeomorph.refl (𝓡 d) X.carrier ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hδ))
  isLocalDiffeomorph_outCollar := W.isLocalDiffeomorph_outCollar
  isOrientationPreserving_inCollar := W.isOrientationPreserving_inCollar.comp
    ((isOrientationPreserving_id _).prodMap (isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
    (W.isLocalDiffeomorph_inCollar.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
  isOrientationReversing_outCollar := W.isOrientationReversing_outCollar
  disjoint_collars := W.disjoint_collars.mono_left (range_comp_subset_range _ _)
  boundary_eq := W.boundary_eq.trans
    (by rw [← image_zero_comp_shrink W.inCollar hδ])

/-- The identity map, from a bordism to the one with shrunk incoming collar. -/
def Bordism.Iso.shrinkIn (W : Bordism X Y) {δ : ℝ} (hδ : 0 < δ) :
    Bordism.Iso W (W.shrinkIn hδ) where
  toDiffeomorph := Diffeomorph.refl (collarModel d) W.carrier ∞
  isOrientationPreserving := isOrientationPreserving_id _
  inCollar_eq x :=
    (Bordism.eventually_halfLineCoord_lt x (show 0 < δ / 8 by linarith)).mono fun p hp ↦
      congrArg (fun s ↦ W.inCollar (p.1, s)) (shrinkCoord_of_le hδ hp.le).symm
  outCollar_eq _ := .rfl

namespace CornerBordism

variable {W W' : Bordism X Y}

/-- The bordism with corners with the collar of the side over the source shrunk below `δ`. -/
def shrinkIn (M : CornerBordism W W') {δ : ℝ} (hδ : 0 < δ) :
    CornerBordism (W.shrinkIn hδ) (W'.shrinkIn hδ) where
  carrier := M.carrier
  orientation := M.orientation
  botCollar := M.botCollar
  topCollar := M.topCollar
  inSide := M.inSide ∘ Prod.map id (shrinkCoord δ)
  outSide := M.outSide
  isOpenEmbedding_botCollar := M.isOpenEmbedding_botCollar
  isOpenEmbedding_topCollar := M.isOpenEmbedding_topCollar
  isOpenEmbedding_inSide := M.isOpenEmbedding_inSide.comp
    (IsOpenEmbedding.id.prodMap (isOpenEmbedding_shrinkCoord hδ))
  isOpenEmbedding_outSide := M.isOpenEmbedding_outSide
  isLocalDiffeomorph_botCollar := M.isLocalDiffeomorph_botCollar
  isLocalDiffeomorph_topCollar := M.isLocalDiffeomorph_topCollar
  isLocalDiffeomorph_inSide := M.isLocalDiffeomorph_inSide.comp
    ((Diffeomorph.refl (collarModel d) (X.carrier × Icc (0 : ℝ) 1) ∞).isLocalDiffeomorph.prodMap
      (isLocalDiffeomorph_shrinkCoord hδ))
  isLocalDiffeomorph_outSide := M.isLocalDiffeomorph_outSide
  isOrientationPreserving_botCollar := M.isOrientationPreserving_botCollar
  isOrientationReversing_topCollar := M.isOrientationReversing_topCollar
  isOrientationReversing_inSide := IsOrientationPreserving.comp (g := M.inSide)
    (o' := X.sideCollarOrientation) M.isOrientationReversing_inSide
    ((isOrientationPreserving_id _).prodMap (isOrientationPreserving_shrinkCoord hδ)
      mdifferentiable_id ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
    (M.isLocalDiffeomorph_inSide.mdifferentiable (by simp))
    (mdifferentiable_id.prodMap ((isLocalDiffeomorph_shrinkCoord hδ).mdifferentiable (by simp)))
  isOrientationPreserving_outSide := M.isOrientationPreserving_outSide
  disjoint_faces := M.disjoint_faces
  disjoint_sides := M.disjoint_sides.mono_left (range_comp_subset_range _ _)
  boundary_eq := M.boundary_eq.trans (by rw [← image_zero_comp_shrink M.inSide hδ]; rfl)
  botCollar_inCollar x :=
    (((continuous_id.prodMap (isLocalDiffeomorph_shrinkCoord hδ).contMDiff.continuous).prodMap
      continuous_id).tendsto' ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1))
      ((x, 0), 0) (by simp [shrinkCoord_zero hδ])).eventually (M.botCollar_inCollar x)
  botCollar_outCollar := M.botCollar_outCollar
  topCollar_inCollar x :=
    (((continuous_id.prodMap (isLocalDiffeomorph_shrinkCoord hδ).contMDiff.continuous).prodMap
      continuous_id).tendsto' ((x, (0 : EuclideanHalfSpace 1)), (0 : EuclideanHalfSpace 1))
      ((x, 0), 0) (by simp [shrinkCoord_zero hδ])).eventually (M.topCollar_inCollar x)
  topCollar_outCollar := M.topCollar_outCollar

/-- Shrinking the side reparametrises bottom and top by the identity map. -/
theorem isEquivalent_shrinkIn (M : CornerBordism W W') {δ : ℝ} (hδ : 0 < δ) :
    IsEquivalent (M.postcomp (Bordism.Iso.shrinkIn W' hδ))
      ((M.shrinkIn hδ).precomp (Bordism.Iso.shrinkIn W hδ)) :=
  ⟨Diffeomorph.refl (cornerModel d) M.carrier ∞, isOrientationPreserving_id _, fun _ ↦ .rfl,
    fun _ ↦ .rfl,
    fun x ↦ (Bordism.eventually_halfLineCoord_lt x (show 0 < δ / 8 by linarith)).mono fun p hp ↦
      congrArg (fun s ↦ M.inSide (p.1, s)) (shrinkCoord_of_le hδ hp.le).symm,
    fun _ ↦ .rfl⟩

/-- After enough shrinking the bottom meets the side over the source all along the incoming
collar, and only there. -/
theorem exists_shrinkIn_compat (M : CornerBordism W W') :
    ∃ (δ : ℝ) (hδ : 0 < δ),
      (∀ p : X.Collar, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
        M.botCollar ((W.shrinkIn hδ).inCollar q.1, q.2) =
          (M.shrinkIn hδ).inSide (cylinderCollarBot X.carrier (q.1.1, q.2), q.1.2)) ∧
      (∀ p : X.Collar, ∀ᶠ q : X.Collar × EuclideanHalfSpace 1 in 𝓝 (p, 0),
        M.topCollar ((W'.shrinkIn hδ).inCollar q.1, q.2) =
          (M.shrinkIn hδ).inSide (cylinderCollarTop X.carrier (q.1.1, q.2), q.1.2)) ∧
      (∀ w, w ∉ range (W.shrinkIn hδ).inCollar →
        M.botCollar (w, 0) ∉ (M.shrinkIn hδ).inSide '' {p | halfLineCoord p.2 ≤ 5}) ∧
      (∀ w, w ∉ range (W'.shrinkIn hδ).inCollar →
        M.topCollar (w, 0) ∉ (M.shrinkIn hδ).inSide '' {p | halfLineCoord p.2 ≤ 5}) := by
  obtain ⟨δ₁, hδ₁, e₁, m₁⟩ := exists_corner_width M.isOpenEmbedding_botCollar.continuous
    M.isOpenEmbedding_inSide.continuous M.isOpenEmbedding_inSide.injective
    W.isOpenEmbedding_inCollar (e := cylinderCollarBot X.carrier) M.botCollar_inCollar
    fun _ a h ↦ ⟨a.1, (M.botCollar_eq_inSide (x := a.1) (u := a.2) h).2.symm⟩
  obtain ⟨δ₂, hδ₂, e₂, m₂⟩ := exists_corner_width M.isOpenEmbedding_topCollar.continuous
    M.isOpenEmbedding_inSide.continuous M.isOpenEmbedding_inSide.injective
    W'.isOpenEmbedding_inCollar (e := cylinderCollarTop X.carrier) M.topCollar_inCollar
    fun _ a h ↦ ⟨a.1, (M.topCollar_eq_inSide (x := a.1) (u := a.2) h).2.symm⟩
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
  · rintro ⟨⟨⟨x, u⟩, r⟩, -, he⟩
    have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < δ₁ := by simpa using hδ₁
    obtain ⟨x', hx⟩ := m₁ w 0 (x, u) (shrinkCoord _ r) h0 (h₁ r) he.symm
    have he' : M.botCollar (W.inCollar (x', shrinkCoord _ r), 0) = M.botCollar (w, 0) :=
      (e₁ x' (shrinkCoord _ r) 0 (h₁ r) h0).trans
        ((congrArg (fun a ↦ M.inSide (a, shrinkCoord _ r)) hx).symm.trans he)
    exact hw ⟨(x', r), congrArg Prod.fst (M.isOpenEmbedding_botCollar.injective he')⟩
  · rintro ⟨⟨⟨x, u⟩, r⟩, -, he⟩
    have h0 : halfLineCoord (0 : EuclideanHalfSpace 1) < δ₂ := by simpa using hδ₂
    obtain ⟨x', hx⟩ := m₂ w 0 (x, u) (shrinkCoord _ r) h0 (h₂ r) he.symm
    have he' : M.topCollar (W'.inCollar (x', shrinkCoord _ r), 0) = M.topCollar (w, 0) :=
      (e₂ x' (shrinkCoord _ r) 0 (h₂ r) h0).trans
        ((congrArg (fun a ↦ M.inSide (a, shrinkCoord _ r)) hx).symm.trans he)
    exact hw ⟨(x', r), congrArg Prod.fst (M.isOpenEmbedding_topCollar.injective he')⟩

end CornerBordism

end Canon
