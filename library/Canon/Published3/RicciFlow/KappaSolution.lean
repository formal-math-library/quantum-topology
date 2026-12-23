/-
Kappa-solutions of the Ricci flow.
-/
import Canon.Published3.RicciFlow.Noncollapsed
import Canon.Published3.RicciFlow.StandardSolution
import Canon.Published3.Riemannian.CurvatureOperator
import Canon.Published3.Riemannian.CurvatureOperatorAt
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# Kappa-solutions

Ancient solutions of the Ricci flow that are noncollapsed on all scales are the models of the
regions of high curvature of a Ricci flow on a closed three-manifold.

* `Published3.RicciFlow.IsKappaSolution κ g`: the family `g t`, `t ≤ 0`, of metrics is a
  `κ`-solution.
-/

open scoped Manifold ContDiff
open Bundle Set

namespace Published3.RicciFlow

open _root_.Riemannian (IsComplete IsRicciFlowOn)
open Published3.Riemannian (IsNonnegCurvatureOperator curvatureOperatorAt scalarCurvatureAt)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The family `g t`, `t ≤ 0`, of Riemannian metrics on the connected `n`-manifold `M` is a
**`κ`-solution**, for a constant `κ > 0`: it is a Ricci flow on `(-∞, 0]` whose curvature is bounded
on compact intervals of time, and at every time the metric is complete, its curvature operator is
nonnegative, its scalar curvature is everywhere positive, and it is `κ`-noncollapsed on all scales.
The metrics `g t` with `t > 0` do not matter.

See more: standard notion (Perelman, The entropy formula for the Ricci flow and its geometric applications, Section 11 ; Kleiner and Lott, Notes on Perelman's papers, Definition 38.1)
Convention: the last time is 0; every metric is noncollapsed by itself, in the sense of Perelman's Definition 4.2; that the scalar curvature is positive everywhere follows, by the strong maximum principle, when no metric is flat, which is Perelman's condition. -/
structure IsKappaSolution (κ : ℝ)
    (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) : Prop where
  /-- The constant is positive. -/
  kappa_pos : 0 < κ
  /-- The manifold is connected. -/
  connectedSpace : ConnectedSpace M
  /-- The metrics form an ancient Ricci flow. -/
  isRicciFlowOn : IsRicciFlowOn g (Iic 0)
  /-- The curvature is bounded on compact intervals of time. -/
  hasBoundedCurvature : HasBoundedCurvature g (Iic 0)
  /-- The metrics are complete. -/
  isComplete : ∀ t ∈ Iic (0 : ℝ), IsComplete (g t)
  /-- The curvature operators are nonnegative. -/
  isNonnegCurvatureOperator : ∀ t ∈ Iic (0 : ℝ), ∀ x,
    IsNonnegCurvatureOperator (curvatureOperatorAt (g t) x)
  /-- The scalar curvature is everywhere positive. -/
  scalarCurvatureAt_pos : ∀ t ∈ Iic (0 : ℝ), ∀ x, 0 < scalarCurvatureAt (g t) x
  /-- The metrics are noncollapsed on all scales. -/
  isNoncollapsed : ∀ t ∈ Iic (0 : ℝ), ∀ ρ, IsNoncollapsed (g t) κ ρ

end Published3.RicciFlow
