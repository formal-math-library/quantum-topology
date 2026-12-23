/-
Noncollapsing of Riemannian metrics.
-/
import Canon.Riemannian.Ball
import Canon.Riemannian.CurvatureNorm
import Canon.Riemannian.VolumeMeasure

/-!
# Noncollapsing of Riemannian metrics

A metric is collapsed at a point on some scale when the geodesic ball of that radius has small
curvature, on its own scale, and small volume, compared with a Euclidean ball. Perelman's
noncollapsing theorem excludes this along the Ricci flow.

* `Published3.RicciFlow.IsNoncollapsedAt g κ r x`: the ball of radius `r` about `x` is not
  collapsed.
* `Published3.RicciFlow.IsNoncollapsed g κ ρ`: no ball of radius at most `ρ` is collapsed.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The Riemannian metric `g` on the `n`-manifold `M` is `κ`-noncollapsed at the point `x` on the
scale `r`: if `|Rm| ≤ r⁻²` at every point of the geodesic ball of radius `r` about `x`, then this
ball has volume at least `κ rⁿ`.

See more: standard notion (Perelman, The entropy formula for the Ricci flow and its geometric applications, Definition 4.2)
Convention: the curvature bound is asked on the open ball at the one time of the metric g, not on a parabolic neighbourhood of earlier times; |Rm| is the norm induced by g on tensors. -/
def IsNoncollapsedAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (κ r : ℝ) (x : M) : Prop :=
  letI : MeasurableSpace M := borel M
  haveI : BorelSpace M := ⟨rfl⟩
  (∀ y ∈ Riemannian.ball g x r, Riemannian.curvatureNorm g y ≤ (r ^ 2)⁻¹) →
    ENNReal.ofReal (κ * r ^ n) ≤ Riemannian.volumeMeasure g (Riemannian.ball g x r)

/-- The Riemannian metric `g` is `κ`-noncollapsed on the scale `ρ`: at every point it is
`κ`-noncollapsed on each scale `r` with `0 < r ≤ ρ`.

See more: standard notion (Perelman, The entropy formula for the Ricci flow and its geometric applications, Definition 4.2)
Convention: balls of radius ρ itself are included; leaving them out gives the same notion. -/
def IsNoncollapsed
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (κ ρ : ℝ) : Prop :=
  ∀ (x : M) (r : ℝ), 0 < r → r ≤ ρ → IsNoncollapsedAt g κ r x

end Published3.RicciFlow
