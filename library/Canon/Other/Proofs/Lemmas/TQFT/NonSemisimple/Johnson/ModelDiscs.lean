import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GraphPullback
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Unique
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Basic
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.PairTwist
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.DiscGraph

/-!
# Twist discs of the surgered model

A chart round a leg of the pair of the model, off the surgery circle and carried by the map of the
exterior, is a twist disc of a split triple whose graph comes from the model, whose function has the
sign of the level and whose level holds the band as the chart sees it.

## Main results

* `Canon.JohnsonModel.isTwistDisc_discChart`
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (Space)

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r} {S : DecoratedSurface r}
  {f : X.manifold.carrier → ℝ} {e : S.surface.carrier → X.manifold.carrier}
  {L : SpatialFramedLink} {τ : Fin L.numComponents → ℝ × ℂ → Space}
  {ψ : SphereThree → X.manifold.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → X.manifold.carrier} {T : SpaceRibbonGraph r} {g k : ℕ}
  {β : Bool} {b : ℝ × ℝ → S.surface.carrier}

/-- A chart round a leg of the pair gives a twist disc of radius one half. -/
theorem isTwistDisc_discChart (hg : L.toLink.IsSurgeryGluing X.manifold.orientation τ ψ σ)
    (hk : k < g) (hU : Disjoint L.toLink.image (range (discChart g k β)))
    (hf : ∀ x ∉ L.toLink.image,
      (f (ψ (toSphereThree x)) ≤ 0 ↔ spaceLevel g x ≤ 0) ∧
        (f (ψ (toSphereThree x)) = 0 ↔ spaceLevel g x = 0))
    (he : range e ⊆ f ⁻¹' {0}) (himage : X.graph.image = ψ ∘ toSphereThree '' T.1.image)
    (hT : Disjoint L.toLink.image T.1.image)
    (hax : ∀ p, discChart g k β p ∈ T.1.image → p 0 = 0 ∧ p 1 = 0)
    (hb : IsAnnularBand (𝓡 2) b)
    (hband : ∀ x, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2), e (b (x, s)) = ψ (toSphereThree
      (discChart g k β !₂[1 / 2 * cos (2 * π * x), 1 / 2 * sin (2 * π * x), 2 * s]))) :
    X.IsTwistDisc f e b (ψ ∘ toSphereThree ∘ discChart g k β) (1 / 2) := by
  have hoff : ∀ p, discChart g k β p ∉ L.toLink.image := fun p h =>
    disjoint_left.1 hU h ⟨p, rfl⟩
  refine ⟨hb, fun p => ?_, fun p q h => ?_, fun p => ?_, by norm_num, fun p _ => ?_,
    fun p _ hp => ?_, hband, fun p _ hp => hax p ?_⟩
  · exact (isLocalDiffeomorphAt_discChart hk β p).comp
      (hg := hg.isLocalDiffeomorphAt_comp_toSphereThree (hoff p))
  · exact discChart_injective hk β (hg.injOn_comp_toSphereThree (hoff p) (hoff q) h)
  · exact PreservesOrientationAt.comp (f := discChart g k β) (g := ψ ∘ toSphereThree)
      (hg.preservesOrientationAt (hoff p))
      (isOrientationPreserving_discChart hk β p)
      ((hg.isLocalDiffeomorphAt_comp_toSphereThree (hoff p)).mdifferentiableAt (by simp))
      ((isLocalDiffeomorphAt_discChart hk β p).mdifferentiableAt (by simp))
  · exact (hf _ (hoff p)).1.trans (spaceLevel_discChart_nonpos_iff hk β p)
  · exact (spaceLevel_discChart_eq_zero_iff hk β p).1 ((hf _ (hoff p)).2.1 (he hp))
  · rw [himage] at hp
    obtain ⟨x, hx, h⟩ := hp
    exact hg.injOn_comp_toSphereThree (fun h' => disjoint_left.1 hT h' hx) (hoff p) h ▸ hx

end Canon.JohnsonModel

end
