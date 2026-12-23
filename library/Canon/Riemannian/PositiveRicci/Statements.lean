/-
Hamilton's theorem on closed three-manifolds of positive Ricci curvature.
-/
import Canon.Riemannian.ConstantCurvature
import Canon.Riemannian.Ricci

/-!
# Three-manifolds with positive Ricci curvature

A metric of positive Ricci curvature on a closed three-manifold forces the manifold to carry a
metric of constant positive sectional curvature.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

/-- Hamilton's theorem: if a closed connected smooth `3`-manifold has a Riemannian metric whose
Ricci curvature is everywhere positive, then on the same smooth manifold there is a Riemannian
metric all of whose sectional curvatures are one positive constant.

Catalogue: qt-thm-w-step-positive-ricci-curvature -/
theorem exists_constantPositiveCurvature_of_positiveRicci {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (hg : HasPositiveRicciCurvature g) :
    ∃ (g' : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (κ : ℝ),
      0 < κ ∧ HasConstantCurvature g' κ := sorry

end Riemannian
