import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CoverRegion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationBox

/-!
# Modifications in two disjoint boxes

A modification in one box leaves a disjoint box as it was, so that the second box is one of the
first modification.

## Main results

* `Canon.ColouredTriple.IsModificationWith.isModificationBox_of_disjoint`
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → X.manifold.carrier}

/-- The coupons that the two coupons of a modification draw lie in the box. -/
lemma drawnCoupons_mem_modificationBox {P V W : UnrolledWeightModule r}
    (f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)])
    (g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)])
    {q} (hq : q ∈ (modificationDiagram f g).drawnCoupons) (p) : q.2 p ∈ modificationBox := by
  obtain ⟨k, x, hx, hgen, hC⟩ := hq
  obtain ⟨⟨ha, hb⟩, ha', hb'⟩ := p.2
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at ha hb ha' hb'
  rw [hC p]
  rcases k with _ | _ | k
  · cases hx
    simp [SlicedTangle.couponBox, modificationBox]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · cases hx
    simp [SlicedTangle.couponBox, modificationBox]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · cases hx

variable {P₁ W₁ : UnrolledWeightModule r} {α₁ : ℂ}
  {f₁ : CouponColour (UnrolledWeightModule r) [(P₁, true)]
    [(highestWeightModule r α₁, true), (W₁, true)]}
  {g₁ : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α₁, true), (W₁, true)]
    [(P₁, true)]}
  {P₂ W₂ : UnrolledWeightModule r} {α₂ : ℂ}
  {f₂ : CouponColour (UnrolledWeightModule r) [(P₂, true)]
    [(highestWeightModule r α₂, true), (W₂, true)]}
  {g₂ : CouponColour (UnrolledWeightModule r) [(highestWeightModule r α₂, true), (W₂, true)]
    [(P₂, true)]}
  {G₁ G₂ G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}
  {ω₁ : singularHomology 1 ↥G₁.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {ω₂ : singularHomology 1 ↥G₂.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
  {ω' : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}

/-- A modification leaves a box disjoint from its own as it was. -/
theorem IsModificationWith.isModificationBox_of_disjoint {hG₁ : G₁.numEnds = 0}
    (h₁ : X.IsModificationWith φ₁ f₁ g₁ G₁ ω₁) (h₂ : X.IsModificationBox P₂ φ₂)
    (hd : Disjoint (φ₁ '' modificationBox) (φ₂ '' modificationBox)) :
    IsModificationBox ⟨X.manifold, G₁, hG₁, ω₁⟩ P₂ φ₂ where
  projective := h₂.projective
  isLocalDiffeomorphAt := h₂.isLocalDiffeomorphAt
  injective := h₂.injective
  isOrientationPreserving := h₂.isOrientationPreserving
  disjoint_coupon c := by
    rcases h₁.couponsAlong_eq.subset ⟨c, rfl⟩ with ⟨c', hc'⟩ | ⟨q, hq, hc'⟩
    · rw [image_congr (g := X.graph.coupon c') fun p hp =>
        (congrFun (congrArg Prod.snd hc') ⟨p, hp⟩).symm]
      exact h₂.disjoint_coupon c'
    · refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      exact disjoint_left.1 hd ⟨q.2 ⟨p, hp⟩, drawnCoupons_mem_modificationBox f₁ g₁ hq _,
        congrFun (congrArg Prod.snd hc') ⟨p, hp⟩⟩
  strandsAlong_eq := (EmbeddedRibbonGraph.strandsAlong_eq_of_subset h₁.strandsAlong_compl
    (subset_compl_iff_disjoint_left.2 hd)).trans h₂.strandsAlong_eq

variable {hG₁ : G₁.numEnds = 0}

end Canon.ColouredTriple

end
