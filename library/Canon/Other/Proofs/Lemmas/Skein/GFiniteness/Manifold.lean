import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Splitting
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Avoid
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.Components
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.GraphModels

/-!
# Finiteness of skein modules of ribbon categories of closed manifolds

Every connected closed three-manifold is split by two connected graph models, off whose spines
graphs span, and a closed manifold has finitely many components. So finiteness follows once, in
connected manifolds, states of graph models span and are told apart.

## Main statements

* `RibbonSkeinModule.finite_of_hasColours`: finiteness for every closed three-manifold.
-/

noncomputable section

open TensorProduct Submodule TopologicalSpace
open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory

namespace Canon.RibbonSkeinModule

universe w v u

variable {R : Type w} [CommRing R] (K : Type*) [Field K] [Algebra R K]
  {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V] [BraidedCategory V]
  [RibbonCategory V] [Preadditive V] [Linear R V] (C : Skein.SkeinColours V R)
  (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  (o : ManifoldOrientation (𝓡 3) M)

/-- If, in the graph models of a connected closed three-manifold, the states of connected models
span and those of all are told apart, its skein module of a ribbon category is finite-dimensional
over `K`. -/
theorem finite_of_hasColours_of_connected [ConnectedSpace M]
    (hspan : ∀ Γ : Skein.GraphModel o, Γ.IsConnectedGraph → Γ.HasColourSpanning K C)
    (hprobe : ∀ Γ : Skein.GraphModel o, Γ.HasColourProbes K C) :
    Module.Finite K (K ⊗[R] RibbonSkeinModule o R V) := by
  let N : ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨Γ₁, Γ₂, hd, h₁, h₂, hg, hcarry⟩ := GraphSplitting.exists_graphModels N o
  exact Γ₁.finite_ribbonSkeinModule Γ₂ hd h₁ h₂ hg (span_disjoint_spine_eq_top Γ₁) hcarry
    (hspan Γ₂ h₂) (hprobe Γ₁)

/-- If, in the graph models of the components of a closed three-manifold, the states of connected
models span and those of all are told apart, its skein module of a ribbon category is
finite-dimensional over `K`. -/
theorem finite_of_hasColours
    (hspan : ∀ (U : Opens M) (Γ : Skein.GraphModel (o.restrict U)), CompactSpace U →
      Γ.IsConnectedGraph → Γ.HasColourSpanning K C)
    (hprobe : ∀ (U : Opens M) (Γ : Skein.GraphModel (o.restrict U)), CompactSpace U →
      Γ.HasColourProbes K C) :
    Module.Finite K (K ⊗[R] RibbonSkeinModule o R V) :=
  finite_of_connected fun U hU _ => finite_of_hasColours_of_connected K C U (o.restrict U)
    (fun Γ => hspan U Γ hU) fun Γ => hprobe U Γ hU

end Canon.RibbonSkeinModule

end
