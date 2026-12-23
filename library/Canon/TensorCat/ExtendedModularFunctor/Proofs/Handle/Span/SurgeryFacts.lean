/-
Surgery along one tube in a bordism, read without the change of model.
-/
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryComponents

/-!
# Surgery along one tube, read in the bordism

The facts of a surgery along one tube, stated for the maps between the manifolds of the bordisms
over the half-space.

## Main results

* `BordismPresentation.ModularFunctor.IsTubeSurgery.isLocalDiffeomorphAt` and its companions.
-/

open scoped Manifold ContDiff Topology
open BordismB Set Filter Function Manifold

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {P Q : ClosedOrientedManifold 2} {Z W : BordismB P Q} {τ : Circle × ℂ → Z.carrier}
  {σ : Fin 1 → Circle × ℂ → W.carrier} {ψ : Z.carrier → W.carrier}

/-- The maps show `W` as the surgery of `Z` along the tube `τ`. -/
abbrev IsTubeSurgery (Z W : BordismB P Q) (τ : Circle × ℂ → Z.carrier)
    (σ : Fin 1 → Circle × ℂ → W.carrier) (ψ : Z.carrier → W.carrier) : Prop :=
  Z.toOther.IsSurgeryAlong W.toOther (fun _ : Fin 1 => fun p => Z.toOtherPoint (τ p))
    (fun i p => W.toOtherPoint (σ i p)) fun x => W.toOtherPoint (ψ (Z.toOtherPoint.symm x))

/-- The exterior of the tube in the other part of the library. -/
theorem toOtherPoint_mem_exterior_iff {x : Z.carrier} :
    Z.toOtherPoint x ∈ (⋃ _ : Fin 1, Canon.coreCircle fun p => Z.toOtherPoint (τ p))ᶜ ↔
      x ∉ Canon.coreCircle τ := by
  rw [iUnion_const]
  exact not_congr ⟨fun ⟨c, hc⟩ => ⟨c, Z.toOtherPoint.injective hc⟩,
    fun ⟨c, hc⟩ => ⟨c, congrArg Z.toOtherPoint hc⟩⟩

/-- The new exterior in the other part of the library. -/
theorem toOtherPoint_mem_newExterior_iff {y : W.carrier} :
    W.toOtherPoint y ∈ (⋃ i : Fin 1, Canon.coreCircle fun p => W.toOtherPoint (σ i p))ᶜ ↔
      y ∉ Canon.coreCircle (σ 0) := by
  rw [(iUnion_congr fun i => by rw [Subsingleton.elim i 0]).trans (iUnion_const _)]
  exact not_congr ⟨fun ⟨c, hc⟩ => ⟨c, W.toOtherPoint.injective hc⟩,
    fun ⟨c, hc⟩ => ⟨c, congrArg W.toOtherPoint hc⟩⟩

namespace IsTubeSurgery

variable (h : IsTubeSurgery Z W τ σ ψ)

include h

/-- Off the core the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt {x : Z.carrier} (hx : x ∉ Canon.coreCircle τ) :
    IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ ψ x := by
  have h1 := ((Z.toOtherDiffeomorph.isLocalDiffeomorph x).comp _ _
    (Canon.Bordism.IsSurgeryAlong.isLocalDiffeomorphAt h
      (toOtherPoint_mem_exterior_iff.2 hx))).comp _ _
    (W.toOtherDiffeomorph.symm.isLocalDiffeomorph _)
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq h1 (Eventually.of_forall fun y => ?_)
  show W.toOtherPoint.symm (W.toOtherPoint (ψ (Z.toOtherPoint.symm (Z.toOtherPoint y)))) = ψ y
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- The gluing map is injective off the core. -/
theorem injOn : InjOn ψ (Canon.coreCircle τ)ᶜ := fun x hx y hy e =>
  Z.toOtherPoint.injective (h.gluing.injOn (toOtherPoint_mem_exterior_iff.2 hx)
    (toOtherPoint_mem_exterior_iff.2 hy)
    (by show W.toOtherPoint (ψ _) = W.toOtherPoint (ψ _); simp only [Equiv.symm_apply_apply, e]))

/-- The exterior of the tube is mapped onto that of the new tube. -/
theorem image_compl : ψ '' (Canon.coreCircle τ)ᶜ = (Canon.coreCircle (σ 0))ᶜ := by
  have e := h.gluing.image_compl
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine toOtherPoint_mem_newExterior_iff.1 (e.subset ⟨_, toOtherPoint_mem_exterior_iff.2 hx, ?_⟩)
    show W.toOtherPoint (ψ _) = _
    rw [Equiv.symm_apply_apply]
  · intro hy
    obtain ⟨u, hu, hu'⟩ := e.superset (toOtherPoint_mem_newExterior_iff.2 hy)
    obtain ⟨x, rfl⟩ := Z.toOtherPoint.surjective u
    refine ⟨x, toOtherPoint_mem_exterior_iff.1 hu, W.toOtherPoint.injective ?_⟩
    rw [← hu']
    show _ = W.toOtherPoint (ψ _)
    rw [Equiv.symm_apply_apply]

/-- The punctured tube goes to the punctured new tube with the circles exchanged. -/
theorem gluing_eq (c : Circle) {x : ℂ} (hx : x ≠ 0) :
    ψ (τ (c, x)) = σ 0 (Canon.exchangeCircles (c, x)) := by
  refine W.toOtherPoint.injective (Eq.trans ?_ (h.gluing.gluing 0 c x hx))
  show _ = W.toOtherPoint (ψ _)
  rw [Equiv.symm_apply_apply]

/-- The new tube is an open embedding. -/
theorem isOpenEmbedding_newTube : Topology.IsOpenEmbedding (σ 0) := by
  have e : σ 0 = W.toOtherDiffeomorph.symm ∘ fun p => W.toOtherPoint (σ 0 p) :=
    funext fun p => (Equiv.symm_apply_apply _ _).symm
  rw [e]
  exact W.toOtherDiffeomorph.symm.toHomeomorph.isOpenEmbedding.comp
    (h.gluing.newTube_isOpenEmbedding 0)

/-- Near the incoming end the gluing map carries collar to collar. -/
theorem eventually_inCollar (y : P.carrier) :
    ∀ᶠ p in 𝓝 (halfLineMk 0, y), ψ (Z.inCollar p) = W.inCollar p := by
  have h1 := h.comp_inCollar y
  rw [← BordismB.halfLineMk_zero] at h1
  filter_upwards [continuous_swap.continuousAt.tendsto.eventually h1] with p hp
  refine W.toOtherPoint.injective (Eq.trans ?_ hp)
  show _ = W.toOtherPoint (ψ (Z.toOtherPoint.symm (Z.toOtherPoint (Z.inCollar p))))
  rw [Equiv.symm_apply_apply]

/-- Near the outgoing end the gluing map carries collar to collar. -/
theorem eventually_outCollar (y : Q.carrier) :
    ∀ᶠ p in 𝓝 (halfLineMk 0, y), ψ (Z.outCollar p) = W.outCollar p := by
  have h1 := h.comp_outCollar y
  rw [← BordismB.halfLineMk_zero] at h1
  filter_upwards [continuous_swap.continuousAt.tendsto.eventually h1] with p hp
  refine W.toOtherPoint.injective (Eq.trans ?_ hp)
  show _ = W.toOtherPoint (ψ (Z.toOtherPoint.symm (Z.toOtherPoint (Z.outCollar p))))
  rw [Equiv.symm_apply_apply]

end IsTubeSurgery

end BordismPresentation.ModularFunctor

end
