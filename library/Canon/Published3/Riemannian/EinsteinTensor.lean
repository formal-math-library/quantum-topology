/-
The Einstein tensor of a Riemannian metric.
-/
import Canon.Published3.Riemannian.ScalarCurvature

/-!
# The Einstein tensor

* `Published3.Riemannian.einsteinTensor g y v w`: the Einstein tensor `Ric - (R / 2) g` of a metric
  `g` written in coordinates on `ℝⁿ`.

In dimension three the value `-G (v, v)` on a unit vector `v` is the sectional curvature of the
plane orthogonal to `v`.
-/

namespace Published3.Riemannian

/-- The **Einstein tensor** `G = Ric - (R / 2) g` at the point `y`, on two vectors `v` and `w`, of a
metric `g` written in coordinates on `ℝⁿ`, with the Ricci tensor `Ric` and the scalar curvature `R`.

See more: A. Einstein, Die Feldgleichungen der Gravitation
Convention: `Ric` and `R` are positive on spheres; the source has metrics of signature (3, 1), here the metric is Riemannian. -/
noncomputable def einsteinTensor {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Riemannian.ricci g y v w - scalarCurvature g y / 2 * g y v w

end Published3.Riemannian
