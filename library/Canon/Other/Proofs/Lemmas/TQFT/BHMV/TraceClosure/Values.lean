import Canon.Other.Proofs.Lemmas.Skein.Homotopy.CollisionTimes
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PairUnique
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Reduction
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RelativeSurgery
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaInvariance
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.ThetaValue
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryAxiom

/-!
# Values of connected closed bordisms and spanning fillings

A closed linked bordism diffeomorphic to a connected manifold has the value of the functional of
that manifold on the carried link, and any connected filling of a connected surface has links
whose vectors span, also when they are asked to miss a point.

## Main results

* `Canon.LinkedBordism.thetaValue_eq_apply_of_diffeomorph`
* `Canon.bhmvSpace.span_vector_avoiding_eq_top`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {p : ℕ} {a : ℂˣ} {θ : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty → ℂ}

/-- A closed linked bordism diffeomorphic to a connected manifold has the value of the functional
of the manifold on the carried link, times the power of `κ` of its weight. -/
theorem LinkedBordism.thetaValue_eq_apply_of_diffeomorph (hθ : ∀ W, IsThetaValue p a W (θ W))
    {X : ClosedOrientedManifold 3} [ConnectedSpace X.carrier]
    {Φ : SkeinModule X.orientation ℂ a →ₗ[ℂ] ℂ}
    (hΦ : ∀ (K : FramedLink (𝓡 3) X.carrier) v, X.IsPairValue p a K v →
      v = Φ (SkeinModule.mk X.orientation ℂ a K))
    (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty)
    (Ψ : W.bordism.carrier ≃ₘ^∞⟮collarModel 2, 𝓡 3⟯ X.carrier)
    (hΨ : IsOrientationPreserving W.bordism.orientation X.orientation Ψ)
    (L : FramedLink (𝓡 3) X.carrier)
    (hL : tangentMap (collarModel 2) (𝓡 3) Ψ '' W.link.support = L.support) :
    θ W = LinkDiagram.bhmvKappa p a ^ W.weight * Φ (SkeinModule.mk X.orientation ℂ a L) := by
  have hW : W.link.support = tangentMap (𝓡 3) (collarModel 2) Ψ.symm '' L.support := by
    rw [← hL, image_image_tangentMap (fun v _ => Ψ.mdifferentiable (by simp) _)
      fun v _ => Ψ.symm.mdifferentiable (by simp) _]
    conv_lhs => rw [← image_id W.link.support]
    refine image_congr fun v _ => ?_
    rw [show ⇑Ψ.symm ∘ ⇑Ψ = id from funext Ψ.symm_apply_apply, tangentMap_id]
  obtain ⟨v, hv, hθv⟩ := (isThetaValue_iff_of_diffeomorph (W := W) (X := X) (φ := Ψ.symm)
    (IsOrientationPreserving.symm_diffeomorph (φ := Ψ) hΨ) hW).1 (hθ W)
  rw [hθv, hΦ _ v hv]

/-- Equivalent closed linked bordisms have one value. -/
theorem LinkedBordism.thetaValue_congr (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, IsThetaValue p a W (θ W))
    {W W' : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty}
    (h : W.IsEquivalent W') : θ W = θ W' :=
  IsThetaValue.unique (fun A hA L s t hs ht => by
    obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
    exact (hΦ L s hs).trans (hΦ L t ht).symm) ((hθ W).of_isEquivalent h) (hθ W')

/-- The links missing a given point of a connected filling of a connected surface span. -/
theorem bhmvSpace.span_vector_avoiding_eq_top (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p))
    (hθ : ∀ W, LinkedBordism.IsThetaValue p a W (θ W)) {S : ExtendedSurface}
    [ConnectedSpace S.surface.carrier] (H : WeightedBordism ExtendedSurface.empty S)
    [ConnectedSpace H.bordism.carrier] (z₀ : H.bordism.carrier) :
    Submodule.span ℂ {u | ∃ (L : FramedLink (collarModel 2) H.bordism.carrier)
      (hL : ∀ i t, (L.band i t).proj ∈ (collarModel 2).interior H.bordism.carrier),
      (∀ i t, (L.band i t).proj ≠ z₀) ∧ u = bhmvSpace.vector θ (H.withLink L hL)} = ⊤ := by
  have hinv : ∀ {W W'}, LinkedBordism.IsEquivalent W W' → θ W = θ W' :=
    fun {W W'} h => LinkedBordism.thetaValue_congr hp ha hθ h
  have huniq : ∀ (W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty) x y,
      W.IsThetaValue p a x → W.IsThetaValue p a y → x = y := fun W x y =>
    LinkedBordism.IsThetaValue.unique fun A hA L s t hs ht => by
      obtain ⟨Φ, hΦ, -⟩ := A.exists_pairFunctional hp ha
      exact (hΦ L s hs).trans (hΦ L t ht).symm
  have hκ := LinkDiagram.bhmvKappa_ne_zero ha hp
  have hmul : ∀ W V : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
      θ (W.comp V) = θ W * θ V := fun W V => huniq _ _ _ (hθ _) ((hθ W).comp hκ (hθ V))
  have hweight : ∀ k : ℤ, ∃ c : ℂ,
      ∀ W : LinkedBordism ExtendedSurface.empty ExtendedSurface.empty,
        θ { W with weight := W.weight + k } = c * θ W := fun k =>
    ⟨_, fun W => huniq _ _ _ (hθ _) ((hθ W).add_weight hκ k)⟩
  have htop : linkSpan θ H = ⊤ := linkSpan_eq_top hinv hmul H fun x _ =>
    vector_mem_linkSpan_of_reflTransGen (fun H H' n τ σ ψ h _ L hL =>
      WeightedBordism.vector_mem_linkSpan_of_isSurgeryAlong hp ha hθ h L hL) H x
      (Bordism.reflTransGen_isSurgeryAlong _ _) hinv hweight
  refine top_le_iff.1 (htop.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨⟨L, hL⟩, rfl⟩
  obtain ⟨L', hiso, hL', hd⟩ := Skein.exists_isotopic_disjoint (I := collarModel 2)
    (M := H.bordism.carrier) (by simp) L (k := fun (_ : Unit) (_ : ℝ) => z₀)
    (fun _ => contMDiff_const) (fun _ _ => rfl)
    ((collarModel 2).isOpen_interior (n := ∞) (M := H.bordism.carrier) (by simp))
    (H.withLink L hL).link_subset_interior
  refine Submodule.subset_span ⟨L', fun i t => hL' (L'.proj_band_mem_image i t), fun i t h => ?_,
    vector_congr hinv (WeightedBordism.isEquivalent_withLink _ hiso _ _)⟩
  exact disjoint_left.1 (hd ()) (L'.proj_band_mem_image i t) ⟨0, h.symm⟩

end Canon

end
