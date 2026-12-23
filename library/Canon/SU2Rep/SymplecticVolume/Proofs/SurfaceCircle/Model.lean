/-
A banded link in a surface times the circle as a framed link in a standard setting.
-/
import Canon.Bridge.Proofs.QuantumRep.GraphKnotBridge
import Canon.Bridge.Proofs.Surface.ClosedModel
import Canon.Bridge.Proofs.Surface.OfType
import Canon.Bridge.Proofs.WRT.LinkTraceValue
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Other.Proofs.Lemmas.Skein.Tubular.Threading

/-!
# A model of a banded link for computing its traces

A banded link in an oriented product of a closed surface and the circle is a framed link in
`X × Circle` for a copy `X` of the surface in `Type`, and the values of its normalised trace at
complex roots are the values of the functional of the product on that link over the value on the
empty link.

## Main results

* `ConjectureProofs.SymplecticVolume.exists_linkModel`: the model.
-/

open scoped Manifold ContDiff
open Polynomial

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- A banded link in `S × S¹` has a model in `X × Circle`: a framed link over the same curves,
whose values are the values of the normalised trace times the value of the empty link. -/
theorem exists_linkModel {g : ℕ} (Sg : Surface.ClosedOriented S g)
    {o : Manifold.Orientation (𝓡 3) M} {φ : M → S × Circle}
    (hφ : o.IsProduct Sg.orientation Surface.circleOrientation φ)
    {k : ℕ} {K : Knot.Link (𝓡 3) M k} (TK : Knot.Tube K) :
    ∃ (X : Canon.ClosedOrientedManifold 2) (_ : ConnectedSpace X.carrier)
      (N : Canon.ClosedOrientedManifold 3) (_ : ConnectedSpace N.carrier)
      (e : (X.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)
      (Ψ : S ≃ₜ X.carrier)
      (L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle))
      (hn : L.numComponents = k),
      Canon.IsSurfaceOfType g 0 X.carrier ∧
      Canon.IsOrientationPreserving (X.orientation.prod Canon.TQFT.circleOrientation)
        N.orientation e ∧
      (∀ i t, L.curve (Fin.cast hn.symm i) t = Prod.map Ψ id (φ (K i (2 * Real.pi * t)))) ∧
      ∀ (F : Type) [CommRing F] (A : Fˣ) (r : ℕ) (t : F),
        WRT.IsLinkTrace A r o TK t →
        ∀ (f : F →+* ℂ) (a : ℂˣ), a = Units.map (f : F →* ℂ) A →
        IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) →
        ∀ (Φ : Canon.SkeinModule N.orientation ℂ a →ₗ[ℂ] ℂ),
          (∀ (K' : Canon.FramedLink (𝓡 3) N.carrier) v, N.IsPairValue (2 * r) a K' v →
            v = Φ (Canon.SkeinModule.mk N.orientation ℂ a K')) →
          f t * Φ (Canon.SkeinModule.mk N.orientation ℂ a (Canon.FramedLink.emptyLink _ _)) =
            Φ (Canon.SkeinModule.mk N.orientation ℂ a (L.map e.contMDiff e.injective
                fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective)) := by
  have := Sg.isOfType.compactSpace
  have := Sg.isOfType.connectedSpace
  obtain ⟨⟨ψ, rfl⟩, hor⟩ := hφ
  have : T2Space M := ψ.toHomeomorph.symm.t2Space
  have : CompactSpace M := ψ.toHomeomorph.symm.compactSpace
  obtain ⟨N, Φ, hΦ⟩ := o.exists_closedOrientedManifold
  obtain ⟨X, Ψ, hΨ⟩ := Sg.orientation.exists_closedOrientedManifold_other
    (m := 2) finrank_euclideanSpace_fin
  have : ConnectedSpace X.carrier := Ψ.toHomeomorph.surjective.connectedSpace Ψ.continuous
  let e : (X.carrier × Circle) ≃ₘ^∞⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier :=
    (Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans (ψ.symm.trans Φ)
  have : ConnectedSpace N.carrier := e.toHomeomorph.surjective.connectedSpace e.continuous
  have he : Canon.IsOrientationPreserving (X.orientation.prod Canon.TQFT.circleOrientation)
      N.orientation e := by
    have h₁ : ((Manifold.Orientation.ofOther X.orientation).prod
        Surface.circleOrientation).Preserves (Sg.orientation.prod Surface.circleOrientation)
        (Ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)) :=
      hΨ.diffeomorph_symm.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _)
        (Ψ.symm.mdifferentiable (by simp)) mdifferentiable_id
    have h := (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      (h₁.diffeomorph_trans ((hor.diffeomorph_symm (f := ψ)).diffeomorph_trans hΦ))
    rwa [Manifold.Orientation.toOther_prod, Surface.toOther_circleOrientation,
      Manifold.Orientation.toOther_ofOther, Manifold.Orientation.toOther_ofOther] at h
  let TN := TK.map Φ Φ.contMDiff Φ.injective
    fun x => (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective
  let L : Canon.FramedLink ((𝓡 2).prod (𝓡 1)) (X.carrier × Circle) :=
    TN.radiusLink.map e.symm.contMDiff e.symm.injective
      fun x => (e.symm.mfderivToContinuousLinearEquiv (by simp) x).injective
  have hLe : L.map e.contMDiff e.injective
      (fun x => (e.mfderivToContinuousLinearEquiv (by simp) x).injective) = TN.radiusLink := by
    have key : ∀ (i : Fin TN.radiusLink.numComponents) (t : ℝ),
        tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) e
          (tangentMap (𝓡 3) ((𝓡 2).prod (𝓡 1)) e.symm (TN.radiusLink.band i t)) =
        TN.radiusLink.band i t := fun i t => by
      rw [← tangentMap_comp_at _ (e.mdifferentiable (by simp) _)
        (e.symm.mdifferentiable (by simp) _), show ⇑e ∘ ⇑e.symm = id from
          funext e.apply_symm_apply, tangentMap_id, id_eq]
    simp only [L, Canon.FramedLink.map]
    congr 1
    funext i t
    exact key i t
  refine ⟨X, ‹_›, N, ‹_›, e, Ψ.toHomeomorph, L, rfl,
    (Sg.isOfType.of_homeomorph Ψ.toHomeomorph).isSurfaceOfType, he, fun i t => ?_,
    fun F _ A r t ht f a hfa ha Z hZ => ?_⟩
  · show Prod.map Ψ id (ψ (Φ.symm (Φ (TK i (2 * Real.pi * t, 0))))) = _
    rw [Φ.symm_apply_apply, TK.core]
    rfl
  · have h := (WRT.IsColouredLinkTrace.map (ht : WRT.IsColouredLinkTrace A r o TK _ t) Φ
      hΦ).map_mul_apply_emptyLink f hfa ha Z hZ
    rw [hLe, h]
    simp [Canon.SkeinModule.threadEach_X, TN]

end ConjectureProofs.SymplecticVolume
