/-
Metrics on three-manifolds whose curvature is pinched toward positive.
-/
import Canon.Published5.RicciSurgery.SectionalCurvatures

/-!
# Curvature pinched toward positive

* `Published5.RicciSurgery.IsPinchedTowardPositive t g`: the curvature of the metric `g` on a
  three-manifold is pinched toward positive at the time `t`.

The theorem of Hamilton and Ivey says that the metrics of a Ricci flow on a closed three-manifold
have this property if the sectional curvatures are at least `-1` at the time `0`.
-/

open scoped Manifold ContDiff
open Real

namespace Published5.RicciSurgery

/-- The curvature of the Riemannian metric `g` on a three-manifold is pinched toward positive at the
time `t`: the scalar curvature `R` is at least `-6 / (4 t + 1)`, and if the least sectional
curvature `-X` at a point is negative, then `R ≥ 2 X (log X + log (1 + t) - 3)` there.

See more: Hamilton (1999), Non-singular solutions of the Ricci flow on three-manifolds, 4.1
See more: Bessières, Besson, Maillot, Ricci flow on open 3-manifolds and positive scalar curvature,
arXiv:1001.1458, Section 3.1, (2)–(3), curvature pinched toward positive; Cao, Zhu,
Hamilton-Perelman's Proof of the Poincaré Conjecture and the Geometrization Conjecture,
arXiv:math/0612069, Section 2.4
Convention: -X is a sectional curvature, half of the eigenvalue of the curvature operator in Hamilton's paper; the constants are those for sectional curvatures of at least -1 at the time 0. -/
structure IsPinchedTowardPositive {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] (t : ℝ)
    (g : RiemannianMetric 3 M) : Prop where
  /-- The scalar curvature has a lower bound that tends to zero. -/
  le_scalarCurvature (x : M) : -6 / (4 * t + 1) ≤ scalarCurvature g x
  /-- Where there is a sectional curvature far below zero, the scalar curvature is far above zero.
  -/
  le_of_isLeast (x : M) (X : ℝ) : 0 < X → IsLeast (sectionalCurvatures g x) (-X) →
    2 * X * (log X + log (1 + t) - 3) ≤ scalarCurvature g x

end Published5.RicciSurgery
