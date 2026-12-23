import Canon.Other.Proofs.Lemmas.Manifold.SumFour
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Join
import Canon.Other.Proofs.Lemmas.TQFT.LinkedBordism.Parts

/-!
# Fillings side by side with a reparametrised boundary

Two linked fillings side by side, their union of boundaries carried to a surface by a
diffeomorphism: up to the weight this is the join glued to the cylinder of the diffeomorphism, and
it does not see in which order four fillings are grouped.

## Main definitions

* `Canon.LinkedBordism.sideBySide`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

namespace LinkedBordism

variable {S P Q P₁ Q₁ P₂ Q₂ S₁ S₂ : ExtendedSurface}

/-- Two fillings side by side, their boundaries carried to one surface. -/
def sideBySide (a : LinkedBordism ExtendedSurface.empty P)
    (b : LinkedBordism ExtendedSurface.empty Q)
    (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation
      S.surface.orientation e) : LinkedBordism ExtendedSurface.empty S :=
  (precomp (S' := ExtendedSurface.empty) emptyDouble
    (fun z => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) z) (a.sum b)).postcomp
    e he

/-- A join glued to a cylinder is the side by side filling, up to the weight. -/
theorem isEquivalent_join_comp_cylinder (a : LinkedBordism ExtendedSurface.empty P)
    (b : LinkedBordism ExtendedSurface.empty Q)
    (e : (P.disjointUnion Q).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving (P.disjointUnion Q).surface.orientation
      S.surface.orientation e) :
    ((a.join b).comp (cylinder e he)).IsEquivalent
      { sideBySide a b e he with weight := ((a.join b).comp (cylinder e he)).weight } := by
  have : IsEmpty ExtendedSurface.empty.surface.carrier :=
    inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty 2).carrier)
  have hD : (a.join b).IsEquivalent (precomp (S' := ExtendedSurface.empty) emptyDouble
      (fun z => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) z) (a.sum b)) :=
    cylinder_comp _ _ (preservesLagrangian_of_isEmpty inferInstance _) _
  have h₁ := hD.comp (IsEquivalent.refl (cylinder e he))
  have h₂ := isEquivalent_comp_cylinder (T := P.disjointUnion Q) (T' := S)
    (precomp (S' := ExtendedSurface.empty) emptyDouble
      (fun z => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) z) (a.sum b)) e he
  rw [← h₁.weight_eq] at h₂
  exact h₁.trans h₂

/-- Side by side fillings of side by side fillings regroup. -/
theorem exists_diffeomorph_sideBySide_four (a : LinkedBordism ExtendedSurface.empty P₁)
    (b : LinkedBordism ExtendedSurface.empty Q₁) (c : LinkedBordism ExtendedSurface.empty P₂)
    (d : LinkedBordism ExtendedSurface.empty Q₂)
    (e₁ : (P₁.disjointUnion Q₁).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₁.surface.carrier)
    (h₁ : IsOrientationPreserving (P₁.disjointUnion Q₁).surface.orientation
      S₁.surface.orientation e₁)
    (e₂ : (P₂.disjointUnion Q₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S₂.surface.carrier)
    (h₂ : IsOrientationPreserving (P₂.disjointUnion Q₂).surface.orientation
      S₂.surface.orientation e₂)
    (e : (S₁.disjointUnion S₂).surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (he : IsOrientationPreserving (S₁.disjointUnion S₂).surface.orientation
      S.surface.orientation e)
    (τ : ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.carrier
      ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier)
    (hτ : IsOrientationPreserving
      ((P₁.disjointUnion P₂).disjointUnion (Q₁.disjointUnion Q₂)).surface.orientation
      S.surface.orientation τ)
    (hτ' : ∀ q, τ (diffeomorphSumFour (𝓡 2) P₁.surface.carrier Q₁.surface.carrier
      P₂.surface.carrier Q₂.surface.carrier ∞ q) = e (Sum.map e₁ e₂ q)) :
    ∃ φ : (sideBySide (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂) e he).bordism.carrier
        ≃ₘ^∞⟮collarModel 2, collarModel 2⟯
        (sideBySide (sideBySide (S := P₁.disjointUnion P₂) a c (Diffeomorph.refl _ _ _)
            (isOrientationPreserving_id _))
          (sideBySide (S := Q₁.disjointUnion Q₂) b d (Diffeomorph.refl _ _ _)
            (isOrientationPreserving_id _)) τ hτ).bordism.carrier,
      IsOrientationPreserving
          (sideBySide (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂) e he).bordism.orientation
          (sideBySide (sideBySide (S := P₁.disjointUnion P₂) a c (Diffeomorph.refl _ _ _)
              (isOrientationPreserving_id _))
            (sideBySide (S := Q₁.disjointUnion Q₂) b d (Diffeomorph.refl _ _ _)
              (isOrientationPreserving_id _)) τ hτ).bordism.orientation φ ∧
      (∀ p, φ ((sideBySide (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂) e he).bordism.outCollar
          p) =
        (sideBySide (sideBySide (S := P₁.disjointUnion P₂) a c (Diffeomorph.refl _ _ _)
            (isOrientationPreserving_id _))
          (sideBySide (S := Q₁.disjointUnion Q₂) b d (Diffeomorph.refl _ _ _)
            (isOrientationPreserving_id _)) τ hτ).bordism.outCollar p) ∧
      tangentMap (collarModel 2) (collarModel 2) φ ''
          (sideBySide (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂) e he).link.support =
        (sideBySide (sideBySide (S := P₁.disjointUnion P₂) a c (Diffeomorph.refl _ _ _)
            (isOrientationPreserving_id _))
          (sideBySide (S := Q₁.disjointUnion Q₂) b d (Diffeomorph.refl _ _ _)
            (isOrientationPreserving_id _)) τ hτ).link.support := by
  refine ⟨diffeomorphSumFour (collarModel 2) a.bordism.carrier b.bordism.carrier c.bordism.carrier
    d.bordism.carrier ∞,
    isOrientationPreserving_diffeomorphSumFour (collarModel 2) _ _ _ _, ?_, ?_⟩
  · rintro ⟨s, t⟩
    obtain ⟨q, rfl⟩ := e.surjective s
    obtain ⟨r, rfl⟩ : ∃ r, Sum.map e₁ e₂ r = q :=
      (e₁.sumCongr e₂).surjective q
    show Sum.elim (Sum.map Sum.inl Sum.inl) (Sum.map Sum.inr Sum.inr)
        (Manifold.sumProdMap _ _ (e.symm (e (Sum.map e₁ e₂ r)), t)) =
      Manifold.sumProdMap _ _ (τ.symm (e (Sum.map e₁ e₂ r)), t)
    rw [e.symm_apply_apply, ← hτ' r, τ.symm_apply_apply]
    rcases r with (r | r) | (r | r) <;>
      simp [Manifold.sumProdMap, sideBySide, diffeomorphSumFour, postcomp, precomp,
          Bordism.postcomp,
        Bordism.precomp, LinkedBordism.sum, WeightedBordism.sum, Bordism.sum] <;> rfl
  · let φ := diffeomorphSumFour (collarModel 2) a.bordism.carrier b.bordism.carrier
        c.bordism.carrier
      d.bordism.carrier ∞
    show tangentMap (collarModel 2) (collarModel 2) φ ''
        ((sideBySide a b e₁ h₁).sum (sideBySide c d e₂ h₂)).link.support =
      ((sideBySide (S := P₁.disjointUnion P₂) a c (Diffeomorph.refl _ _ _)
          (isOrientationPreserving_id _)).sum
        (sideBySide (S := Q₁.disjointUnion Q₂) b d (Diffeomorph.refl _ _ _)
          (isOrientationPreserving_id _))).link.support
    refine (image_support_sum (sideBySide a b e₁ h₁) (sideBySide c d e₂ h₂) (g := φ)
      fun q _ => φ.mdifferentiable (by simp) q).trans ?_
    refine (congrArg₂ (· ∪ ·)
      (image_support_sum a b (g := φ ∘ Sum.inl) fun q _ =>
        (φ.mdifferentiable (by simp) _).comp q (mdifferentiableAt_inl q))
      (image_support_sum c d (g := φ ∘ Sum.inr) fun q _ =>
        (φ.mdifferentiable (by simp) _).comp q (mdifferentiableAt_inr q))).trans ?_
    symm
    refine (support_sum _ _).trans ?_
    refine (congrArg₂ (· ∪ ·)
      (image_support_sum a c (g := Sum.inl) fun q _ => mdifferentiableAt_inl q)
      (image_support_sum b d (g := Sum.inr) fun q _ => mdifferentiableAt_inr q)).trans ?_
    exact union_union_union_comm _ _ _ _

end LinkedBordism

end Canon

end
