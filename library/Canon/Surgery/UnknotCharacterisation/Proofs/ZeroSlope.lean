/-
The zero surgery on the unknot tells the unknot apart.
-/
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Surgery.UnknotCharacterisation.Proofs.UnknotTube
import Canon.Surgery.Witnesses.UnknotLensSpace
import Canon.Surgery.ZeroSurgery.Proofs.PropertyR

/-!
# The slope zero and the unknot

The zero surgery on the unknot is `S¹ × S²`, so a knot that shares it is the unknot by Property R.

## Main result

* `FurtherProofs.UnknotSurgery.isotopicB_unknot_of_zeroSurgery_homeomorph`
-/

noncomputable section

open Knot Metric
open scoped Manifold ContDiff

namespace FurtherProofs.UnknotSurgery

-- the statements were elaborated without these instances of `Geometry.Manifold.VectorField`
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

/-- A knot with a zero surgery homeomorphic to the zero surgery on the unknot is isotopic to the
unknot. -/
theorem isotopicB_unknot_of_zeroSurgery_homeomorph
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
    (hT : T.IsZeroFramed) {U : Tube unknot.toSphere} (hU : U.IsZeroFramed)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![0] ![1] oM)
    {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
    (hN : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U ![0] ![1] oN)
    (f : M ≃ₜ N) : K.IsotopicB unknot.toSphere := by
  have e₀ : (![0] : Fin 1 → ℤ) = fun _ => 0 := funext fun i => by fin_cases i; rfl
  have e₁ : (![1] : Fin 1 → ℤ) = fun _ => 1 := funext fun i => by fin_cases i; rfl
  rw [e₀, e₁] at hM hN
  obtain ⟨e⟩ := Surgery.Unknot.nonempty_homeomorph_circle_prod_sphere_of_isDehnSurgery _
    (isDehnSurgery_tube_zero_of_unknot_surgery hU hN.2.1
      (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hN))
  exact isotopic_unknot_of_isDehnSurgery_proved K T hT M
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hM) ⟨f.trans e⟩

end FurtherProofs.UnknotSurgery
