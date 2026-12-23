import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Complex.Basic

/-!
# The round metric of the Riemann sphere

The Riemann sphere `ℂ ∪ {∞}` is the complex projective line, and its Fubini–Study metric is the
metric of a round sphere. It is given here in the coordinate `z` of the plane `ℂ`. In the coordinate
`1 / z` around infinity it has the same expression.

## Main definitions

* `Published3.fubiniStudyMetric z`: the Fubini–Study metric at the point `z`, a bilinear form on the
  tangent space `ℂ`.
-/

namespace Published3

/-- The **Fubini–Study metric** of the Riemann sphere, its round metric: `|dz|² / (1 + |z|²)²` in
the coordinate `z`. At the point `z` it is the bilinear form `(v, w) ↦ ⟨v, w⟩ / (1 + |z|²)²` on the
tangent space `ℂ`, where `⟨v, w⟩` is the real part of `v̄ w`. The expression in the coordinate
`1 / z` is the same, so the metric extends to the point at infinity.

See more: standard textbooks
Convention: normalised to the sphere of radius `1 / 2`, which has curvature `4` and area `π`. -/
noncomputable def fubiniStudyMetric (z : ℂ) : ℂ →L[ℝ] ℂ →L[ℝ] ℝ :=
  ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ • innerSL ℝ

end Published3
