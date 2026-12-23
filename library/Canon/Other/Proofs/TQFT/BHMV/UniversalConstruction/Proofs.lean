import Canon.Other.Proofs.Lemmas.TQFT.BHMV.FieldTheory.Assembly
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryAxiom
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Other.Proofs.Skein.SkeinModule
import Canon.Other.Proofs.TQFT.BHMV.UniversalConstruction
import Canon.Other.Proofs.TQFT.Weighted.FieldTheory
import Mathlib.RingTheory.Finiteness.Defs

/-!
# The Reshetikhin–Turaev topological field theory in Kauffman bracket form: proof
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Canon

/-- For `p ≥ 3` and a primitive `2p`-th root of unity `a`, the universal construction on `θ_p`
gives a topological field theory with finite-dimensional spaces, which are quotients of the skein
modules of handlebodies and carry the sesquilinear form of gluing.

Route: the source cites Blanchet, Habegger, Masbaum and Vogel. Existence of `θ_p` is from surgery
presentations (`ClosedOrientedManifold.exists_isLinkPresentedBy`); its uniqueness and linearity in
the skein from Kirby's theorem, used for presentations of the sphere only
(`SpatialFramedLink.IsPresentationFunctional.eq`,
`ClosedOrientedManifold.exists_pairFunctional`). The surgery axiom is
`WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong`; the quotients of skein modules follow
from it and surgery rel boundary between connected fillings
(`Bordism.reflTransGen_isSurgeryAlong`); finiteness is `bhmvSpace.finite_of_connected`, the tensor
property `Neck.exists_connectedSpace_linkSpan_le_joinSpan` with
`Neck.exists_vector_shellFilling`, the form `bhmvSpace.exists_form` with the conjugation
`LinkedBordism.thetaValue_reverse`. Departures: weights and Lagrangians stand for
`p₁`-structures, and surgeries rel boundary come from slices of handles in place of Kirby
calculus or Cerf theory for bordisms. -/
theorem exists_bhmv_tqft_proved (p : ℕ) (hp : 3 ≤ p) (a : ℂˣ)
    (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    (∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        ∃! x, W.IsThetaValue p a x) ∧
      ∀ θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ,
        (∀ W, LinkedBordism.IsThetaValue p a W (θ W)) →
        (∀ S, Module.Finite ℂ (bhmvSpace θ S)) ∧
        (∃ F : LinkedFieldTheory ℂ (bhmvSpace θ),
          (∀ {S T} (M : LinkedBordism S T) (x : LinkedBordism ExtendedSurface.empty S),
            F.map M (bhmvSpace.vector θ x) = bhmvSpace.vector θ (x.comp M)) ∧
          (∀ W, F.unit (bhmvSpace.vector θ W) = θ W) ∧
          (∀ {S} (x : LinkedBordism ExtendedSurface.empty S),
            F.map x (F.unit.symm 1) = bhmvSpace.vector θ x) ∧
          (∀ {S S'} (x : LinkedBordism ExtendedSurface.empty S)
            (y : LinkedBordism ExtendedSurface.empty S'),
            F.tensor S S' (bhmvSpace.vector θ x ⊗ₜ bhmvSpace.vector θ y) =
              bhmvSpace.vector θ (x.join y)) ∧
          (∀ {S T} (M : LinkedBordism S T) (k : ℤ),
            F.map { M with weight := M.weight + k } =
              LinkDiagram.bhmvKappa p a ^ k • F.map M)) ∧
        (∀ (S : ExtendedSurface) (g : ℕ) (H : WeightedBordism ExtendedSurface.empty S),
          IsHandlebody g H.bordism.carrier →
          ∃ q : SkeinModule (I := (𝓡 2).prod (𝓡∂ 1)) H.bordism.orientation ℂ a →ₗ[ℂ]
              bhmvSpace θ S,
            Function.Surjective q ∧
            ∀ (L : FramedLink ((𝓡 2).prod (𝓡∂ 1)) H.bordism.carrier)
              (hL : ∀ i t, (L.band i t).proj ∈
                ((𝓡 2).prod (𝓡∂ 1)).interior H.bordism.carrier),
              q (SkeinModule.mk (I := (𝓡 2).prod (𝓡∂ 1)) H.bordism.orientation ℂ a L) =
                bhmvSpace.vector θ ⟨H, L, LinkedBordism.image_subset_interior hL⟩) ∧
        (∀ S : ExtendedSurface, ∃ B : bhmvSpace θ S →ₗ[ℂ] bhmvSpace θ S →ₗ⋆[ℂ] ℂ,
          ∀ x y : LinkedBordism ExtendedSurface.empty S,
            B (bhmvSpace.vector θ x) (bhmvSpace.vector θ y) = θ (x.comp y.reverse)) :=
  let ⟨huniq, htqft⟩ := exists_bhmv_tqft_of p hp a ha fun _ hθ _ _ _ _ _ _ _ h _ L hL =>
    WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hθ h L hL
  ⟨huniq, fun θ hθ =>
    let ⟨hfinite, ⟨F, hF, hunit, hvec, hjoin⟩, hquot, hform⟩ := htqft θ hθ
    ⟨hfinite, ⟨F, hF, hunit, hvec, hjoin, fun M k => bhmvSpace.map_add_weight hp ha hθ
      (fun W _ hx => (huniq W).unique hx (hθ W)) F hF M k⟩, hquot, hform⟩⟩

end Canon

end
