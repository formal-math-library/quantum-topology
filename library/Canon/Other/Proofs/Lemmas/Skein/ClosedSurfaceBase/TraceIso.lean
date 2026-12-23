import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SurfaceGroupReduced
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceCells.FundamentalGroup
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.SurfaceAlgebraEquiv
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Skein.TraceHom

/-!
# The trace identification of a closed surface at `A = -1`

For a connected closed oriented surface the skein algebra at `A = -1` is the coordinate ring of the
character variety by a trace homomorphism.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinAlgebra

open CharacterVariety

/-- The skein algebra at `A = -1` of a connected closed oriented surface is identified with the
coordinate ring of its character variety by a trace homomorphism. -/
theorem exists_algEquiv_isTraceHom_neg_one (S : ClosedOrientedManifold 2)
    [ConnectedSpace S.carrier] (x : S.carrier) :
    ∃ e : SkeinAlgebra S.orientation ℂ (-1 : ℂˣ) ≃ₐ[ℂ]
        coordinateRing (FundamentalGroup S.carrier x),
      IsTraceHom x e.toAlgHom := by
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  have := Relator.isReduced_characterRing_of_surfaceGroup
    (SurfaceCells.isFreeGroup_or_surfaceGroup (𝓡 2) hE x)
  have : LocallyPathConnectedSpace S.carrier := locallyPathConnectedSpace_of_modelWithCorners (𝓡 2)
  obtain ⟨φ, hφ⟩ := exists_algEquiv_coordinateRing_of_isReduced hE S.orientation x
  refine ⟨φ, hE, pathConnectedSpace_iff_connectedSpace.2 ‹_›, .inl ⟨rfl, fun γ g hg => ?_⟩⟩
  funext χ
  exact (hφ γ.flatLift (fun _ => g) (fun _ => hg) χ).trans
    (show (-1 : ℂ) ^ 1 * ∏ _ : Fin 1, traceFunction _ g χ = -traceFunction _ g χ by
      rw [Fin.prod_univ_one, pow_one, neg_one_mul])

end Canon.SkeinAlgebra
