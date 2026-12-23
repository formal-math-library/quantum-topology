/-
Proof of Hamilton's theorem on three-manifolds of positive Ricci curvature.
-/
import Canon.Lemmas.Riemannian.PositiveRicci.Assembly
import Canon.Riemannian.PositiveRicci.Statements
import Canon.Riemannian.RicciFlow.Proofs

/-!
# Positive Ricci curvature: the proof

* `Riemannian.exists_constantPositiveCurvature_of_positiveRicci_proved`: a closed connected
  3-manifold of positive Ricci curvature has a metric of constant positive sectional curvature.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

/-- The proof of `Riemannian.exists_constantPositiveCurvature_of_positiveRicci`.

Route: the maximal Ricci flow from the metric (`ricciFlow_shortTime_proved`,
`exists_isMaximalRicciFlow`, `time_le_of_le_scal`) has pinched curvature by the maximum principle
(`exists_isPinchedFlow`). Departures from Hamilton: his gradient estimate, Myers' theorem, the
normalised flow and interpolation are not used; instead every derivative of the curvature is
bounded pointwise by a power of the scalar curvature `R`
(`Global.IsPinchedFlow.exists_derivSq_le`), so `R g` converges with all derivatives in each chart
(`Global.IsPinchedFlow.exists_chart_limit`) to a metric of constant curvature `1/6`
(`Coord.exists_limit_curvature`, `exists_hasConstantCurvature_of_tendsto`). -/
theorem exists_constantPositiveCurvature_of_positiveRicci_proved {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hg : HasPositiveRicciCurvature g) :
    ∃ (g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (κ : ℝ),
      0 < κ ∧ HasConstantCurvature g' κ := by
  obtain ⟨hex, huniq, hblow⟩ := ricciFlow_shortTime_proved 3 M
  exact exists_hasConstantCurvature_of_shortTime hex huniq hblow g hg

end Riemannian
