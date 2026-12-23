import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SignTwist
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SpinInput
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.TraceIso

/-!
# Skein algebras of closed surfaces at `±1` and their character varieties

For a connected closed oriented surface the skein algebra at `1` is the coordinate ring of the
character variety by the trace homomorphism of each spin structure, and so at `1` and at `-1` it
is that ring by some trace homomorphism.

## Main results

* `Canon.ClosedOrientedManifold.exists_algEquiv_isSpinTraceHom`
* `Canon.ClosedOrientedManifold.exists_algEquiv_isTraceHom`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.ClosedOrientedManifold

open CharacterVariety

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]

/-- At `u = 1` each spin structure of a connected closed oriented surface identifies the skein
algebra with the coordinate ring of the character variety by its trace homomorphism. -/
theorem exists_algEquiv_isSpinTraceHom (x : S.carrier) {u : ℂˣ} (hu : u = 1)
    {v₀ : NonzeroTangent (𝓡 2) S.carrier} (σ : SpinStructure v₀) :
    ∃ e : SkeinAlgebra S.orientation ℂ u ≃ₐ[ℂ] coordinateRing (FundamentalGroup S.carrier x),
      SkeinAlgebra.IsSpinTraceHom x σ e.toAlgHom := by
  subst hu
  have : LocallyPathConnectedSpace S.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨e₀, -, -, he₀⟩ := SkeinAlgebra.exists_algEquiv_isTraceHom_neg_one S x
  obtain ⟨s, σ₀, hs, hcirc, hσ⟩ := closedSurface_spinInput S v₀
  refine SkeinAlgebra.exists_algEquiv_isSpinTraceHom finrank_euclideanSpace_fin hs hcirc σ₀ hσ e₀
    ?_ σ
  rcases he₀ with ⟨-, h⟩ | ⟨-, -, h, -⟩
  · exact h
  · exact absurd (congrArg (fun u : ℂˣ => (u : ℂ).re) h) (by norm_num)

/-- At `u = ±1` the skein algebra of a connected closed oriented surface is identified with the
coordinate ring of the character variety by a trace homomorphism. -/
theorem exists_algEquiv_isTraceHom (x : S.carrier) {u : ℂˣ} (hu : u = 1 ∨ u = -1) :
    ∃ e : SkeinAlgebra S.orientation ℂ u ≃ₐ[ℂ] coordinateRing (FundamentalGroup S.carrier x),
      SkeinAlgebra.IsTraceHom x e.toAlgHom := by
  rcases hu with rfl | rfl
  · have : LocallyPathConnectedSpace S.carrier :=
      locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
    have : PathConnectedSpace S.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
    obtain ⟨-, σ, -⟩ := closedSurface_spinInput S ⟨⟨x, v⟩, hv⟩
    obtain ⟨e, he⟩ := exists_algEquiv_isSpinTraceHom S x rfl σ
    exact ⟨e, finrank_euclideanSpace_fin, ‹_›, .inr ⟨_, σ, he⟩⟩
  · exact SkeinAlgebra.exists_algEquiv_isTraceHom_neg_one S x

end Canon.ClosedOrientedManifold

end
