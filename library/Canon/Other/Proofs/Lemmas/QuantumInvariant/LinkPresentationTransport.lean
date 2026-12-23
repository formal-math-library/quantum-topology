import Canon.Other.Proofs.Lemmas.Knot.SphereChart
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.GluingPostcomp
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkSupport
import Canon.Other.Proofs.QuantumInvariant.WRT.Pair

/-!
# Surgery presentations of links carried along diffeomorphisms

An orientation-preserving diffeomorphism carries a presentation of a framed link in a manifold to
one of the image link, so the invariants of pairs do not change.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

variable {M N : ClosedOrientedManifold 3} {φ : M.carrier ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ N.carrier}

/-- A presentation of a link presents its image under an orientation-preserving diffeomorphism. -/
theorem IsLinkPresentedBy.of_diffeomorph
    (hφ : IsOrientationPreserving M.orientation N.orientation φ)
    {L : FramedLink (𝓡 3) M.carrier} {K : FramedLink (𝓡 3) N.carrier}
    (hK : tangentMap (𝓡 3) (𝓡 3) φ '' L.support = K.support) {D : LinkDiagram}
    {S : Finset D.Component} (h : M.IsLinkPresentedBy L D S) : N.IsLinkPresentedBy K D S := by
  obtain ⟨F, hF, strand, e, hv, he, τ, ψ, σ, hτ, hg, L', hL, ι, hι⟩ := h
  have himm : ∀ x, Injective (mfderiv (𝓡 3) (𝓡 3) φ x) := fun x =>
    (bijective_differential (φ.isLocalDiffeomorph x) (by simp)).injective
  refine ⟨F, hF, strand, e, hv, he, τ, φ ∘ ψ, fun i => φ ∘ σ i, hτ,
    hg.postcomp_diffeomorph φ hφ,
    L'.map φ.contMDiff φ.injective himm, ?_, ι, fun j t => ?_⟩
  · exact (FramedLink.isIsotopic_of_support_eq
      (hK.symm.trans (L.support_map φ.contMDiff φ.injective himm).symm)).trans _ _ _
      (hL.map φ.contMDiff φ.injective himm)
  · show tangentMap (𝓡 3) (𝓡 3) φ (L'.band j t) = _
    rw [hι j t]
    generalize (⟨F.curve (e (ι j)) t, (F.blackboard hF.immersed).framing (e (ι j)) t⟩ :
      TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) = v
    by_cases hd : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) v.proj
    · exact (tangentMap_comp_at v (φ.mdifferentiable (by simp) _) hd).symm
    · have hd' : ¬MDifferentiableAt (𝓡 3) (𝓡 3) ((φ ∘ ψ) ∘ toSphereThree) v.proj := fun h' =>
        hd (by
          have := (φ.symm.mdifferentiable (by simp) _).comp v.proj h'
          simpa [comp_def] using this)
      simp only [tangentMap, mfderiv_zero_of_not_mdifferentiableAt hd,
        mfderiv_zero_of_not_mdifferentiableAt hd', zero_apply]
      exact congrArg _ (map_zero (mfderiv (𝓡 3) (𝓡 3) φ ((ψ ∘ toSphereThree) v.proj)))

/-- The invariant of a pair does not change under an orientation-preserving diffeomorphism. -/
theorem IsPairValue.of_diffeomorph (hφ : IsOrientationPreserving M.orientation N.orientation φ)
    {L : FramedLink (𝓡 3) M.carrier} {K : FramedLink (𝓡 3) N.carrier}
    (hK : tangentMap (𝓡 3) (𝓡 3) φ '' L.support = K.support) {p : ℕ} {a : ℂˣ} {x : ℂ}
    (h : M.IsPairValue p a L x) : N.IsPairValue p a K x := by
  obtain ⟨hpa, D, S, hD, hx⟩ := h
  exact ⟨hpa, D, S, hD.of_diffeomorph hφ hK, hx⟩

end Canon.ClosedOrientedManifold

end
