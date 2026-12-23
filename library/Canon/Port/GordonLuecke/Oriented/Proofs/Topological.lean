/-
The oriented complement theorem for piecewise linear knots in the topological category.
-/
import Canon.Knot.PiecewiseLinear
import Canon.Lemmas.Knot.InscribedPaths
import Canon.Lemmas.Knot.OpenCore
import Canon.Lemmas.Knot.OrientedComplement.Isotopy
import Canon.Lemmas.Knot.OrientedComplement.Orientation
import Canon.Lemmas.Port.Notions.Knot.GordonLuecke.Proofs

/-!
# Oriented complements determine piecewise linear knots up to topological isotopy

Piecewise linear knots are cores of open tubes, so the theorem for tame knots applies to them.

## Main results

* `Knot.ambientIsotopic_of_complementHomeomorph`
-/

open Set Metric Topology

namespace Knot

/-- A tame knot of the 3-sphere is the core of a tube that extends to an open embedding of
`S¹ × ℂ`. -/
theorem IsTame.port_isTameKnot {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsTame K) :
    Port.IsTameKnot K := by
  obtain ⟨ν, hν⟩ := h
  obtain ⟨f, hf, hK⟩ := hν.exists_isOpenEmbedding_core
  exact ⟨fun p => f (p.1, p.2), ⟨f, hf, fun _ => rfl⟩, hK⟩

/-- Piecewise linear knots with complements that are homeomorphic preserving orientation are
ambient isotopic in the topological category: they are tame, and tame knots with this property are
ambient isotopic by `Port.areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved`. -/
theorem ambientIsotopic_of_complementHomeomorph
    {K₁ K₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h₁ : IsPiecewiseLinearKnot K₁) (h₂ : IsPiecewiseLinearKnot K₂)
    {f : ↥K₁ᶜ ≃ₜ ↥K₂ᶜ} (hf : Sphere.IsOrientationPreserving f) : AmbientIsotopic K₁ K₂ := by
  have hclosed : ∀ {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}, IsTame K → IsClosed K :=
    fun {K} hK => by
      obtain ⟨ν, hν⟩ := hK
      obtain ⟨g, hg, rfl⟩ := hν.exists_isOpenEmbedding_core
      exact (isCompact_range (hg.continuous.comp (by fun_prop))).isClosed
  exact ambientIsotopic_iff_levelPreserving.2
    (Port.areAmbientIsotopic_of_orientationPreserving_homeomorph_compl_proved
      h₁.isTame.port_isTameKnot h₂.isTame.port_isTameKnot f
      (SphereChart.isOrientationPreservingComplementMap_of_sphere (hclosed h₁.isTame)
        (hclosed h₂.isTame) hf))

end Knot
