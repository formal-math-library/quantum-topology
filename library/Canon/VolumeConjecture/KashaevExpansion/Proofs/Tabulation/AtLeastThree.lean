import Canon.Lemmas.Diagram.Descending
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.TrivialLink
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Tabulation.MinimalDiagram

/-!
# A prime knot has at least three crossings

* `VolumeConjecture.Expansion.three_le_crossingNumber`.
-/

open scoped Manifold

namespace VolumeConjecture.Expansion

open Knot

/-- **A prime knot has crossing number at least three.** -/
theorem three_le_crossingNumber {K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {K₀ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (h₀ : K₀.toSphere.IsotopicB K)
    (hK : K.IsPrime) : 3 ≤ crossingNumber K₀ := by
  by_contra hlt
  obtain ⟨P, o, hP, hc⟩ := Diagram.PD.exists_isDiagramOf_numCrossings_eq K₀
  obtain ⟨D, hD, hn⟩ := hP.exists_crossingNumber_eq
  have h1 : K₀.IsotopicB unknot := hD.isotopic_unknot_of_crossingNumber_le_two (by omega)
  exact hK.1 ⟨le_rfl, one_le_two, (h₀.symm.trans
    (h1.trans trivialLink_one_isotopic_unknot.symm).toSphere).equivalent.unorientedEquivalent⟩

end VolumeConjecture.Expansion
