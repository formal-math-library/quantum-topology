import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Splitting
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.Components

/-!
# Finiteness of skein modules of closed manifolds from states of graph models

Every connected closed three-manifold is split by two connected graph models. So if, in every
connected graph model, the states span and are told apart, the skein modules of closed
three-manifolds are finite-dimensional.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.SkeinModule

/-- If the states of connected graph models span and are told apart, the skein module of a closed
oriented three-manifold is finite-dimensional. -/
theorem finite_of_hasStates {K : Type*} [Field K] {A : Kˣ}
    (hspan : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : ManifoldOrientation (𝓡 3) M) (Γ : Skein.GraphModel o), Γ.IsConnectedGraph →
        Γ.HasStateSpanning A)
    (hprobe : ∀ (M : Type) [TopologicalSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
      (o : ManifoldOrientation (𝓡 3) M) (Γ : Skein.GraphModel o), Γ.IsConnectedGraph →
        Γ.HasStateProbes A)
    (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : ManifoldOrientation (𝓡 3) M) :
    Module.Finite K (SkeinModule o K A) := by
  refine finite_of_connected o fun U hc hn => ?_
  let N : ClosedOrientedManifold 3 := { carrier := U, orientation := o.restrict U }
  have : ConnectedSpace N.carrier := hn
  obtain ⟨Γ₁, Γ₂, hd, h₁, h₂, hg, hcarry⟩ :=
    GraphSplitting.exists_graphModels N (o.restrict U)
  exact Γ₁.finite_skeinModule finrank_euclideanSpace_fin Γ₂ hd h₁ h₂ hg hcarry
    (hspan U (o.restrict U) Γ₂ h₂) (hprobe U (o.restrict U) Γ₁ h₁)

end Canon.SkeinModule

end
