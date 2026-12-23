import Canon.Lemmas.FloerAnalysis.Diagram.CliffordPointed
import Canon.Lemmas.FloerAnalysis.MOV.SurfaceBall
import Canon.Lemmas.Manifold.ConnectedSum.BallChart
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold3.PointedDiagramCongr
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Published2.HeegaardDiagram.Smooth
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-!
# Tests for smooth Heegaard diagrams

* A pointed diagram in general position with a complex structure on its surface is smooth; the
  standard diagram of genus one of the three-sphere is an example.
* The circles have no stops, and their directions do not matter.
* A manifold with a diagram is closed, and a diagram has a basepoint.
-/

namespace Published2.HeegaardDiagram.SmoothSanity

open scoped Manifold ContDiff
open Set Topology

section Property

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {g k : ℕ} {H₁ H₂ : Set M}
  {α β : Fin (g + k - 1) → Circle → M} {w : Fin k → M}

/-- A diagram in general position with a complex structure on its surface is smooth. -/
theorem of_isComplexHeegaardDiagram {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {ι : S → M}
    (h : HeegaardFloer.IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι) :
    IsSmoothDiagram o g k H₁ H₂ α β w := by
  refine ⟨h.isPointed, fun p hp => ?_, h.lower_isSmoothEmbedding, h.upper_isSmoothEmbedding,
    h.exists_crossing⟩
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  rw [← h.complexStructure.range_eq] at hp
  obtain ⟨x, rfl⟩ := hp
  obtain ⟨ψ, hψ, hinj, -, h0, -, h1, h2⟩ :=
    FloerAnalysis.exists_ball_at_surface h.complexStructure x Filter.univ_mem
  exact ⟨ψ, hψ, hinj, h0, h1, h2⟩

/-- The velocity of a lower circle vanishes nowhere. -/
theorem injective_mfderiv_lower (h : IsSmoothDiagram o g k H₁ H₂ α β w) (i : Fin (g + k - 1))
    (s : Circle) : Function.Injective (mfderiv (𝓡 1) (𝓡 3) (α i) s) :=
  (h.lower_isSmoothEmbedding i).isImmersion.injective_mfderiv (by simp) s

/-- The upper circles may be run backwards. -/
theorem reverse_upper (h : IsSmoothDiagram o g k H₁ H₂ α β w) :
    IsSmoothDiagram o g k H₁ H₂ α (fun j u => β j u⁻¹) w := by
  let e : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle := ⟨Equiv.inv Circle, contMDiff_inv _ _, contMDiff_inv _ _⟩
  refine ⟨h.isPointed.congr h.isPointed.lower_isEmbedding
      (fun j => (h.isPointed.upper_isEmbedding j).comp (Homeomorph.inv Circle).isEmbedding)
      (fun _ => rfl) fun j => (Homeomorph.inv Circle).surjective.range_comp (β j),
    h.exists_chart, h.lower_isSmoothEmbedding,
    fun j => (h.upper_isSmoothEmbedding j).comp_diffeomorph e, fun i j s t hst => ?_⟩
  obtain ⟨ε, hε⟩ := h.exists_crossing i j s t⁻¹ hst
  exact ⟨-ε, by simpa using hε.reverse_upper⟩

/-- A manifold with a smooth diagram is compact. -/
theorem compactSpace (h : IsSmoothDiagram o g k H₁ H₂ α β w) : CompactSpace M :=
  h.isPointed.isHeegaardSplitting.compactSpace

/-- A diagram has at least one basepoint. -/
theorem not_isSmoothDiagram_zero {α β : Fin (g + 0 - 1) → Circle → M} {w : Fin 0 → M} :
    ¬ IsSmoothDiagram o g 0 H₁ H₂ α β w :=
  fun h => Manifold3.not_isPointedHeegaardDiagram_zero h.isPointed

end Property

/-- The standard diagram of genus one of the three-sphere is smooth. -/
theorem isSmoothDiagram_clifford :
    IsSmoothDiagram (Manifold.sphereOrientation 3) 1 1 FloerAnalysis.CliffordDiagram.lowerBody
      FloerAnalysis.CliffordDiagram.upperBody
      (fun i => FloerAnalysis.CliffordDiagram.inclusion ∘
        FloerAnalysis.CliffordDiagram.diagram.lower i)
      (fun i => FloerAnalysis.CliffordDiagram.inclusion ∘
        FloerAnalysis.CliffordDiagram.diagram.upper i)
      (FloerAnalysis.CliffordDiagram.inclusion ∘ FloerAnalysis.CliffordDiagram.diagram.w) :=
  of_isComplexHeegaardDiagram FloerAnalysis.CliffordDiagram.isComplexHeegaardDiagram

end Published2.HeegaardDiagram.SmoothSanity
