/-
Zero surgery detects the unknot: proof.
-/
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Surgery.UnknotCharacterisation.Statements
import Canon.Surgery.ZeroSurgery.Proofs.PropertyR

/-!
# Zero surgery detects the unknot: proof

## Main results

* `Knot.isotopicB_unknot_of_zeroSurgery_homeomorphPreserves_proved`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff

namespace Knot

-- the statement was elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- Property R for oriented zero surgery.

Route: an oriented Dehn surgery is a Dehn filling of the exterior of the tube along the same
slope (`Manifold3.SurgeryData.isDehnSurgeryVia`), so that Property R for topological zero surgery
(`Knot.isotopic_unknot_of_isDehnSurgery_proved`) applies. For the slope zero the source cites
Gabai, who shows with foliations that zero surgery on a non-trivial knot is irreducible; this is
`Manifold3.IsDehnSurgery.isIrreducible_other`, and the departure is that thin position and graphs
prove it here. That `S¹ × S²` is reducible is
`Canon.not_isIrreducible_of_homeomorph_circle_prod_sphere`. -/
theorem isotopicB_unknot_of_zeroSurgery_homeomorphPreserves_proved
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (T : Tube K) (hT : T.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] (oM : Manifold.Orientation (𝓡 3) M)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![0] ![1] oM)
    (oS : Manifold.Orientation ((𝓡 1).prod (𝓡 2))
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (f : M ≃ₜ Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (_hf : oM.HomeomorphPreserves oS f) :
    K.IsotopicB unknot.toSphere := by
  have e₀ : (![0] : Fin 1 → ℤ) = fun _ => 0 := funext fun i => by fin_cases i; rfl
  have e₁ : (![1] : Fin 1 → ℤ) = fun _ => 1 := funext fun i => by fin_cases i; rfl
  rw [e₀, e₁] at hM
  obtain ⟨hT2, -, e, h, r, s, he, -, -, hhs, hho, hcov, hdet, hglue⟩ := hM
  have hbh : ∀ i x, Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (h i) x) := fun i x =>
    Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)
  obtain ⟨K', T', hT'⟩ := Manifold3.SurgeryData.exists_tube he.isEmbedding hhs hbh hdet hglue
  exact isotopic_unknot_of_isDehnSurgery_proved K T hT M
    (Manifold3.SurgeryData.isDehnSurgeryVia T' hT' he.isEmbedding hhs hbh hcov hdet
      hglue).isDehnSurgery ⟨f⟩

end Knot
