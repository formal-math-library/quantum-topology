/-
The levels of two configurations of one diagram.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SidesDiffeomorph
import Canon.Trisection.Proofs.LevelOrientation
import Canon.Trisection.Proofs.Standard.Extension
import Canon.Trisection.Proofs.Standard.PositiveCollar

/-!
# Two configurations of one diagram

The identity of the surface carries the curves which bound discs in the sides of one configuration
to those of the other, so it extends over both sides to a positive diffeomorphism of the levels.

## Main results

* `HandleCalculus.IsLevelConfiguration.exists_levelDiffeomorph`: the diffeomorphism.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

open Canon Standard

variable {T : Trisection.Diagram} {Y Y' : Canon.ClosedOrientedManifold 3}
  {c : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y.carrier} {H : Fin 2 → Set Y.carrier}
  {c' : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Y'.carrier} {H' : Fin 2 → Set Y'.carrier}

/-- **The levels of two configurations of one diagram** correspond by a positive diffeomorphism
which is the identity of the thickened surface near the surface. -/
theorem IsLevelConfiguration.exists_levelDiffeomorph [ConnectedSpace Y.carrier]
    [ConnectedSpace Y'.carrier] (h : IsLevelConfiguration T Y c H)
    (h' : IsLevelConfiguration T Y' c' H') :
    ∃ (φ : Y.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y'.carrier) (δ : ℝ), 0 < δ ∧
      (Manifold.Orientation.ofOther Y.orientation).Preserves
        (Manifold.Orientation.ofOther Y'.orientation) φ ∧
      ∀ (x : T.surface.carrier) (w : EuclideanSpace ℝ (Fin 1)),
        |w 0| < δ → φ (c (x, w)) = c' (x, w) := by
  obtain ⟨hcpt, hcon⟩ := h.compactSpace_and_connectedSpace
  have : T2Space T.surface.carrier :=
    (h.isOpenEmbedding.isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : EuclideanSpace ℝ (Fin 1)))).t2Space
  let S : Canon.ClosedOrientedManifold 2 := ⟨T.surface.carrier, T.surface.orientation.toOther⟩
  have : ConnectedSpace S.carrier := hcon
  have hext : ∀ a : Fin 2, ∃ (Ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y.carrier Y'.carrier ∞) (δ : ℝ),
      0 < δ ∧ H a ⊆ Ψ.source ∧ Ψ '' H a = H' a ∧ ∀ p t, |t| < δ →
        levelCollar c a (p, t) ∈ Ψ.source ∧
          Ψ (levelCollar c a (p, t)) = levelCollar c' a (p, t) := fun a => by
    obtain ⟨x, hx, -⟩ := h.exists_sideVertex T.surface.orientation.toOther a
    obtain ⟨Ψ, δ, hδ, hs, hi, hg⟩ := exists_extension (S := S) (S' := S)
      (h.isSideCollar a) (h.closure_side a ▸ h.isSmoothHandlebody a)
      (h'.isSideCollar a) (h'.closure_side a ▸ h'.isSmoothHandlebody a)
      (Diffeomorph.refl (𝓡 2) S.carrier ∞) x
      (fun i => by
        rw [h.closure_side a, hx]
        exact h.exists_sideDisc a i)
      (fun i => by
        rw [h'.closure_side a, hx, Diffeomorph.coe_refl, image_id]
        exact h'.exists_sideDisc a i)
    rw [h.closure_side a] at hs hi
    rw [h'.closure_side a] at hi
    exact ⟨Ψ, δ, hδ, hs, hi, hg⟩
  obtain ⟨Ψ₁, δ₁, hδ₁, hs₁, hi₁, hg₁⟩ := hext 1
  obtain ⟨Ψ₀, δ₀, hδ₀, hs₀, hi₀, hg₀⟩ := hext 0
  have hturn : ∀ {Z : Type} (f : T.surface.carrier × EuclideanSpace ℝ (Fin 1) → Z) p (t : ℝ),
      levelCollar f 1 (p, t) = levelCollar f 0 (p, -t) := fun f p t => by
    refine congrArg (fun w => f (p, w)) ?_
    ext i
    rw [Subsingleton.elim i 0, heightLine_apply, heightLine_apply]
    simp [sideSign]
  obtain ⟨φ, -, -, hφ⟩ := (h.isSideCollar 1).exists_diffeomorph_of_sides (h'.isSideCollar 1)
    (α := id) bijective_id
    (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₀)
    (by rw [h.closure_side 1]; exact hs₁) (by rw [h.closure_side 1, h'.closure_side 1]; exact hi₁)
    (by rw [compl_compl]; exact hs₀) (by rw [compl_compl, compl_compl]; exact hi₀)
    (lt_min hδ₁ hδ₀) (fun p t ht => hg₁ p t (ht.trans_le (min_le_left _ _))) fun p t ht => by
      simp only [id, hturn]
      exact hg₀ p (-t) (by rw [abs_neg]; exact ht.trans_le (min_le_right _ _))
  refine ⟨φ, _, lt_min hδ₁ hδ₀, ?_, fun x w hw => ?_⟩
  · have hp := isOrientationPreserving_of_collars (S := S) (S' := S) h.isOrientationPreserving
      ((h.isSideCollar 1).isLocalDiffeomorph.mdifferentiable (by simp)) h'.isOrientationPreserving
      ((h'.isSideCollar 1).isLocalDiffeomorph.mdifferentiable (by simp))
      (Diffeomorph.refl (𝓡 2) S.carrier ∞) (fun x => by
        rw [show differential (𝓡 2) (𝓡 2) (Diffeomorph.refl (𝓡 2) S.carrier ∞) x =
          ContinuousLinearMap.id ℝ _ from mfderiv_id]
        exact preservesOrientation_id _) φ (lt_min hδ₁ hδ₀) hφ (Classical.arbitrary _)
    rw [← Manifold.Orientation.preserves_toOther_iff _ _ _
      , Manifold.Orientation.toOther_ofOther, Manifold.Orientation.toOther_ofOther]
    exact hp
  · have hw' : heightLine 1 (w 0) = w := by
      ext i
      rw [Subsingleton.elim i 0, heightLine_apply]
      simp [sideSign]
    have := hφ x (w 0) hw
    simpa [levelCollar, hw'] using this

end HandleCalculus

end
