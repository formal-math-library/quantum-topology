/-
Perelman's theorem of no local collapsing for the Ricci flow, stated.
-/
import Canon.Riemannian.Ball
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.RicciFlow
import Canon.Riemannian.VolumeMeasure

/-!
# No local collapsing

* `Riemannian.ricciFlow_noLocalCollapsing`: a Ricci flow on a closed manifold over a finite time
  interval is `κ`-noncollapsed below every given scale.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Riemannian

/-- Perelman's theorem of no local collapsing: for a Ricci flow `g t`, `0 ≤ t < T`, on a closed
`n`-manifold and a scale `ρ > 0` there is `κ > 0` such that every `g t`-ball of radius `r < ρ` on
which `|Rm| ≤ r⁻²` has volume at least `κ rⁿ`.

Catalogue: qt-thm-w-step-no-local-collapsing
See more: Perelman (2002), The entropy formula for the Ricci flow and its geometric applications, 4.1
Convention: curvature is bounded at the time t only; |Rm| is the norm of the full tensor, balls are open and volumes are those of the Riemannian measure of g t. -/
theorem ricciFlow_noLocalCollapsing {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M]
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    {T ρ : ℝ} (hg : IsRicciFlowOn g (Ico 0 T)) (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t ∈ Ico 0 T, ∀ (x : M) (r : ℝ), 0 < r → r < ρ →
      (∀ y ∈ ball (g t) x r, curvatureNorm (g t) y ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure (g t) (ball (g t) x r) := sorry

end Riemannian
