/-
Presentations of nodes carried along by flows.
-/
import Canon.Bridge.Proofs.Kirby.PairPresentation
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.LevelMap

/-!
# Nodes carried along by flows

A composite of flows carries a node with its level and its framed circles to the new node, so it
carries a presentation of the one to a presentation of the other.

## Main results

* `HandleCalculus.IsPairPresentation.exists_of_isAmbient`: presentations follow flows.
-/

noncomputable section

open scoped Manifold ContDiff
open Canon (ClosedOrientedManifold)

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M]

/-- A presentation of the level with the tubes of a node follows flows. -/
theorem IsPairPresentation.exists_of_isAmbient {N N' : Cerf.Node M} (hN : N.IsRegular)
    (hN' : N'.IsRegular) {o : Manifold.Orientation (𝓡 4) M} {Y : ClosedOrientedManifold 3}
    {j : Y.carrier → M} {T : Fin N.count → ℝ → TangentBundle (𝓡 3) Y.carrier}
    {F K : Canon.SpatialFramedLink} {e : Fin N.count ≃ Fin K.numComponents}
    (hj : IsLevelCopy N o Y j)
    (hT : ∀ i t, tangentMap (𝓡 3) (𝓡 4) j (T i t) = nodeBand N i t)
    (hP : IsPairPresentation Y T F K e) (hA : N.IsAmbient N') :
    ∃ (j' : Y.carrier → M) (T' : Fin N'.count → ℝ → TangentBundle (𝓡 3) Y.carrier)
      (e' : Fin N'.count ≃ Fin K.numComponents), IsLevelCopy N' o Y j' ∧
        (∀ i t, tangentMap (𝓡 3) (𝓡 4) j' (T' i t) = nodeBand N' i t) ∧
        IsPairPresentation Y T' F K e' := by
  obtain ⟨ψ, σ, hψ, hlow, hlevel, htube⟩ := hA
  have hj' := hj.map hN hN' (Canon.IsIsotopicToIdIn.contMDiff hψ)
    (Canon.IsIsotopicToIdIn.bijective hψ).1 (hψ.preserves o) hlow hlevel
  obtain ⟨hd, τ, χ, ρ, hτ, g, hK⟩ := hP
  refine ⟨ψ ∘ j, fun i => T (σ.symm i), σ.symm.trans e, hj', fun i t => ?_,
    ⟨hd, τ, χ, ρ, hτ, g, fun i t => hK (σ.symm i) t⟩⟩
  rw [tangentMap_comp_at _ ((Canon.IsIsotopicToIdIn.contMDiff hψ).mdifferentiableAt (by simp))
    (hj.1.mdifferentiableAt (by simp)), hT (σ.symm i) t, nodeBand, nodeBand]
  have e₁ : N'.tube i = ψ ∘ N.tube (σ.symm i) := funext fun p => by
    simpa using htube (σ.symm i) p
  rw [e₁, mfderiv_comp _ ((Canon.IsIsotopicToIdIn.contMDiff hψ).mdifferentiableAt (by simp))
    ((hN.isTubeSystem.contMDiff _).mdifferentiableAt (by simp))]
  rfl

end HandleCalculus

end
