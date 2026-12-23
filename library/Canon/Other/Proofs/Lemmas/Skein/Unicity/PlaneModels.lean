import Canon.Other.Proofs.Lemmas.Manifold.FiniteTypeSurfaceConnected
import Canon.Other.Proofs.Lemmas.Skein.BandModel.Spanning

/-!
# The unicity inputs from plane models

Being a domain passes from the plane models to every surface of finite type, and where band graphs
of plane models obey the rules of the chord calculus, the skein algebra at a root of unity is
finite over its centre.

## Main results

* `Canon.IsFiniteTypeSurface.isDomain_of_plane`
* `Canon.IsFiniteTypeSurface.moduleFinite_center_of_planar_rules`
* `Canon.IsFiniteTypeSurface.finiteType_of_planar_rules`
-/

noncomputable section

open scoped Manifold ContDiff

namespace Canon.IsFiniteTypeSurface

open ChordCalculus Skein.BandModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]

/-- Being a domain passes from the connected plane models to every surface of finite type. -/
theorem isDomain_of_plane {R : Type*} [CommRing R] {A : Rˣ}
    (h : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [ConnectedSpace X]
      (o₀ : ManifoldOrientation (𝓡 2) X), IsFiniteTypeSurface (𝓡 2) X →
        IsDomain (SkeinAlgebra o₀ R A))
    (o : ManifoldOrientation I F) (hF : IsFiniteTypeSurface I F) :
    IsDomain (SkeinAlgebra o R A) := by
  obtain ⟨X, _, _, _, _, _, o₀, f, g, hX, -, -, -, -, -, he⟩ := hF.exists_plane_model o
  obtain ⟨e⟩ := he R A
  have := hX.connectedSpace
  have := h X o₀ hX
  exact e.symm.toMulEquiv.isDomain _

/-- At a root of unity the skein algebra of a surface of finite type is finite over its centre
where band graphs of plane models obey the rules of the chord calculus. -/
theorem moduleFinite_center_of_planar_rules {ζ : ℂˣ} (hζ : IsOfFinOrder ζ)
    (o : ManifoldOrientation I F) (hF : IsFiniteTypeSurface I F)
    (hrules : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
      (o₀ : ManifoldOrientation (𝓡 2) X) (G : BandData X), IsBandGraph o₀ G →
      ∃ C : Rules (Fin G.numEdges) ℂ (SkeinAlgebra o₀ ℂ ζ),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o₀ ℂ ζ G) :
    Module.Finite (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) (SkeinAlgebra o ℂ ζ) := by
  refine hF.moduleFinite_center_of_plane (fun X _ _ _ _ _ o₀ hX => ?_) o
  have := hX.connectedSpace
  exact moduleFinite_center_of_bandGraph_rules hζ hX (hrules X o₀)

/-- The skein algebra of a surface of finite type is finitely generated where band graphs of plane
models obey the rules of the chord calculus. -/
theorem finiteType_of_planar_rules {R : Type*} [CommRing R] {A : Rˣ}
    (o : ManifoldOrientation I F) (hF : IsFiniteTypeSurface I F)
    (hrules : ∀ (X : Type) [TopologicalSpace X] [T2Space X]
      [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
      (o₀ : ManifoldOrientation (𝓡 2) X) (G : BandData X), IsBandGraph o₀ G →
      ∃ C : Rules (Fin G.numEdges) R (SkeinAlgebra o₀ R A),
        C.pos = G.sidePos ∧ C.disc = G.sideDisc ∧ C.val = diagramSkein o₀ R A G) :
    Algebra.FiniteType R (SkeinAlgebra o R A) := by
  obtain ⟨X, _, _, _, _, _, o₀, f, g, hX, -, -, -, -, -, he⟩ := hF.exists_plane_model o
  obtain ⟨e⟩ := he R A
  have := hX.connectedSpace
  exact (finiteType_of_rules hX (hrules X o₀)).equiv e

end Canon.IsFiniteTypeSurface

end
