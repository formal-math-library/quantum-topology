/-
The pinching of Hamilton and Ivey.
-/
import Canon.Published3.Riemannian.ScalarCurvature
import Canon.Riemannian.Curvature
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hamilton–Ivey pinching

Along a Ricci flow on a closed three-manifold the negative part of the curvature becomes small in
comparison with the scalar curvature. Normalised at the time `0`, the flow satisfies at the time `t`
the inequality `R ≥ X (log X + log (1 + t) - 3)`, where `-X < 0` is the least eigenvalue of the
curvature operator, which is twice the least sectional curvature.

* `Published3.RicciFlow.hamiltonIveyBound τ k X`: the lower bound `X (log (τ X) - k)`.
* `Published3.RicciFlow.IsPinchedAt g t y`: a metric in coordinates is pinched at a point, as at the
  time `t` of a flow.
* `Published3.RicciFlow.IsPinched g t`: a Riemannian metric on a three-manifold is pinched.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.RicciFlow

open _root_.Riemannian (sectionalCurvature)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)
open Published3.Riemannian (scalarCurvature)

/-- The lower bound `X ↦ X (log (τ X) - k)` for the scalar curvature in the estimate of **Hamilton
and Ivey**, where `-X` is the least eigenvalue of the curvature operator, `k = 3`, and `τ = 1 + t`
at the time `t`.

See more: standard notion (Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, Theorem 5.3.2 and (5.3.1) (after Hamilton, 1995);
Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607, Definition 10.1;
Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Proposition 3.1)
Convention: X log X + X log(1 + t) − 3 X is written with one logarithm; it is meant for X > 0 and τ > 0. -/
noncomputable def hamiltonIveyBound (τ k X : ℝ) : ℝ := X * (Real.log (τ * X) - k)

/-- The metric `g`, written in coordinates on `ℝ³`, is **pinched towards positive curvature** at the
point `y`, to the degree that a Ricci flow has at the time `t`: its scalar curvature is
`R ≥ -3 / (1 + t)`, and for every plane, of sectional curvature `K`, with `X = -2 K ≥ 1 / (1 + t)`
there holds `R ≥ X (log ((1 + t) X) - 3)`.

See more: standard notion (Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, Theorem 5.3.2 and (5.3.1) (after Hamilton, 1995);
Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607, Definition 10.1;
Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Proposition 3.1)
Convention: the eigenvalues of the curvature operator are twice the sectional curvatures of the planes of an orthonormal frame, so the unit sphere has R = 6 and eigenvalues 2; it is meant for times t ≥ 0. -/
def IsPinchedAt
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (t : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  -3 / (1 + t) ≤ scalarCurvature g y ∧
    ∀ u v : EuclideanSpace ℝ (Fin 3), LinearIndependent ℝ ![u, v] →
      1 / (1 + t) ≤ -2 * sectionalCurvature g y u v →
        hamiltonIveyBound (1 + t) 3 (-2 * sectionalCurvature g y u v) ≤ scalarCurvature g y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The Riemannian metric `g` on the three-manifold `M` is **pinched towards positive curvature** to
the degree of the time `t`: at every point its expression in the preferred chart satisfies the
estimate of Hamilton and Ivey. By their theorem the metrics of a Ricci flow on a closed
three-manifold are pinched at all times if the first one is at the time `0`, as it is when all
sectional curvatures are at least `-1/2`.

See more: standard notion (Cao and Zhu, Hamilton-Perelman's Proof of the Poincaré Conjecture and the
Geometrization Conjecture, arXiv:math/0612069, Theorem 5.3.2 and (5.3.1) (after Hamilton, 1995);
Morgan, Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607, Definition 10.1;
Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Proposition 3.1)
Convention: the estimate is computed in the preferred chart at each point; every chart gives the same. -/
def IsPinched
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) (t : ℝ) : Prop :=
  ∀ x : M, IsPinchedAt (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin 3)) x)) t
    (chartAt (EuclideanSpace ℝ (Fin 3)) x x)

end Published3.RicciFlow
