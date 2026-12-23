import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationAxis
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModifiedTwice
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.ModifiedSum
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.StrandOff
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.Value

/-!
# A modified self-sum

A projective ribbon that crosses the outer sphere of one of the two balls of a self-sum has an
inner point off both; a modification there gives a self-sum with the same pictures in the balls,
classes with non-integral values and the values of the given triples.

## Main results

* `Canon.ColouredTriple.IsSelfSum.exists_strand_off`
* `Canon.ColouredTriple.IsSelfSum.exists_modified`
-/

noncomputable section

open CategoryTheory Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.ColouredTriple

open Skein UnrolledWeightModule

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace IsSelfSum

variable {r : ℕ} [r.AtLeastTwo] {X Y : ColouredTriple r} {φ₁ φ₂ : E3 → Y.manifold.carrier}
  {e : Y.manifold.carrier → X.manifold.carrier}
  {t : List (TangleEnd (UnrolledWeightModule r))} {x : Fin t.length → ℝ}

/-- A ribbon crossing the sphere of radius four of the first ball belongs to a strand with an
inner point off both balls. -/
theorem exists_strand_off (h : X.IsSelfSum Y φ₁ φ₂ e t x)
    {P : SpacePicture (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))}
    (hP : (RibbonPicture.ofGraph Y.graph).restrict (φ₁ '' closedBall 0 4) = P.map φ₁)
    (hdir : ∀ q ∈ P.ribbons, q.direction.proj = q.framed.proj)
    (hc : ∀ c ∈ P.coupons, ∀ p, ‖c.1 p‖ < 1)
    (hexit : ∃ q ∈ P.ribbons, Projective q.colour ∧ ‖q.framed.proj‖ = 4 ∧
      ⟪q.framed.proj, (q.direction.2 : E3)⟫ ≠ 0) :
    ∃ k, Projective (Y.graph.strandColour k) ∧ ∃ s ∈ interior (Y.graph.domain k),
      Y.graph.curve k s ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4 := by
  obtain ⟨q, hq, hpr, hn, hcr⟩ := hexit
  obtain ⟨k, hk, s, hs, hsO, hoff⟩ := h.chart₁.exists_strand_off_mem hP
    (fun c hc' p => (hc c hc' p).trans (by norm_num)) hq (hdir q hq) hn hcr
    (h.chart₂.isClosed_image 4).isOpen_compl
    (disjoint_left.1 h.disjoint ⟨_, mem_closedBall_zero_iff.2 hn.le, rfl⟩)
  exact ⟨k, by rwa [hk], s, hs, fun hm => hm.elim hoff hsO⟩

/-- A self-sum whose piece has a projective strand off both balls is modified off them to one
with non-integral classes and the same values, and off them the modified piece has a copy of space
about a strand round which its class is non-integral. -/
theorem exists_modified (h : X.IsSelfSum Y φ₁ φ₂ e t x) (hX : X.IsCompatible)
    (hY : Y.IsCompatible) (hp : ∃ k, Projective (Y.graph.strandColour k) ∧
      ∃ s ∈ interior (Y.graph.domain k),
        Y.graph.curve k s ∉ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4) :
    ∃ (G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) Y.manifold.carrier) (hG : G.numEnds = 0)
      (θ : singularHomology 1 ↥G.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ))
      (G' : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
        (𝓡 3) X.manifold.carrier) (hG' : G'.numEnds = 0)
      (θ' : singularHomology 1 ↥G'.imageᶜ →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)),
      IsSelfSum ⟨X.manifold, G', hG', θ'⟩ ⟨Y.manifold, G, hG, θ⟩ φ₁ φ₂ e t x ∧
        IsCompatible ⟨X.manifold, G', hG', θ'⟩ ∧ IsCompatible ⟨Y.manifold, G, hG, θ⟩ ∧
        X.IsLocalModification G' θ' ∧
        (∃ γ : C(Circle, ↥G'.imageᶜ),
          ∀ m : ℤ, θ' (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) ∧
        (∃ γ : C(Circle, ↥G.imageᶜ),
          ∀ m : ℤ, θ (loopHomologyClass γ) ≠ QuotientAddGroup.mk (m : ℂ)) ∧
        (∀ U ⊆ φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4,
          (RibbonPicture.ofGraph G).restrict U = (RibbonPicture.ofGraph Y.graph).restrict U) ∧
        (∀ v, X.IsExtendedCGPInvariant v → IsCGPInvariant ⟨X.manifold, G', hG', θ'⟩ v) ∧
        (∀ v, Y.IsExtendedCGPInvariant v → IsCGPInvariant ⟨Y.manifold, G, hG, θ⟩ v) ∧
        ∃ (χ : E3 → Y.manifold.carrier) (μ : C(Circle, ↥G.imageᶜ)),
          IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ χ ∧ Injective χ ∧
          Disjoint (range χ) (φ₁ '' closedBall 0 4 ∪ φ₂ '' closedBall 0 4) ∧
          (∀ z, χ z ∈ G.image ↔ z 0 = 0 ∧ z 1 = 0) ∧
          (∀ w : Circle, (μ w : Y.manifold.carrier) = χ !₂[(w : ℂ).re, (w : ℂ).im, 0]) ∧
          θ (loopHomologyClass μ) ∉ integralDegrees := by
  obtain ⟨Q, χ, hχ, hd⟩ := exists_isModificationBox_off
    ((h.chart₁.isClosed_image 4).union (h.chart₂.isClosed_image 4)) hp
  have := hχ.projective
  obtain ⟨W, f, g, hfg, hW⟩ := exists_modificationCoupons (1 / 2 : ℂ) Q
  obtain ⟨G, hG, θ, G', hG', θ', hm, hm', hs⟩ := h.exists_modification hX hY hχ
    (hd.mono_left subset_union_left) (hd.mono_left subset_union_right) (fun n hn => by
      have h2 : (2 : ℂ) * n = 1 := by rw [← hn]; norm_num
      have h2' : (2 : ℤ) * n = 1 := by exact_mod_cast h2
      omega) hfg hW
  obtain ⟨_, hcomp⟩ := id hm.isCompatible
  obtain ⟨_, hcomp'⟩ := id hm'.isCompatible
  have hl := isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm⟩
  have hl' := isLocalModification_iff.2 ⟨_, _, _, _, _, _, hm'⟩
  refine ⟨G, hG, θ, G', hG', θ', hs, hcomp', hcomp, hl', hl'.exists_omega_ne_int,
    hl.exists_omega_ne_int, fun U hU => hm.restrict_eq_of_disjoint
      ((hd.mono_right (image_subset_range χ _)).mono_left hU), fun v hv => ?_, fun v hv => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := exists_isCGPInvariant hv.not_four_dvd ⟨X.manifold, G', hG', θ'⟩ hv.1 hcomp'
      hl'.exists_omega_ne_int
    exact (hv.eq_of_isLocalModification hl' hy).symm ▸ hy
  · obtain ⟨y, hy⟩ := exists_isCGPInvariant hv.not_four_dvd ⟨Y.manifold, G, hG, θ⟩ hv.1 hcomp
      hl.exists_omega_ne_int
    exact (hv.eq_of_isLocalModification hl hy).symm ▸ hy
  · obtain ⟨ψ, μ, h1, h2, hr, h3, h4, h5⟩ := hm.exists_axisChart
    exact ⟨ψ, μ, h1, h2, (hd.mono_right hr).symm, h3, h4, h5⟩

end IsSelfSum

end Canon.ColouredTriple

end
