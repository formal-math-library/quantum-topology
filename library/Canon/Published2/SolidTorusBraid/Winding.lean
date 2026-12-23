import Canon.Knot.Sphere
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Closed braids traced by a plane curve

A closed braid runs around an axis in the positive direction. For the axis `z₁ = 0` of the
3-sphere in `ℂ²`, its complement is an open solid torus `S¹ × ℂ`, whose point `(e^{iθ}, z)` is the
one on the ray through `(e^{iθ}, z)`. A closed `w`-braid with one component which moves around the
axis with constant speed is then given by the plane curve that its second coordinate follows.

## Main definitions

* `Published2.SolidTorusBraid.IsWindingKnot w W K`: the knot `K` is the closed `w`-braid traced by
  the plane curve `W`.

That the closed braid exists exactly for the smooth closed curves `W` whose `w` strands are
distinct at every time, is proved in `Canon.Published2.SolidTorusBraid.Winding.Sanity`.
-/

open scoped Manifold
open Metric

namespace Published2.SolidTorusBraid

/-- The knot `K` of the 3-sphere is the closed `w`-braid traced by the plane curve `W`: at the
parameter `t` it is the point `(e^{iwt}, W t)` of the open solid torus `S¹ × ℂ`, the complement of
the axis `z₁ = 0`. So `K` runs `w` times around the axis in the positive direction, while its
second coordinate runs once through `W`; the half-disc at the angle `θ` contains the `w` points
`W ((θ + 2πk) / w)` of the knot.

See more: birman-brendle-braids-survey p.13
Convention: the 3-sphere is the unit sphere of ℂ² = ℝ⁴ with z₁ = x₀ + i x₁ and z₂ = x₂ + i x₃; the point (e^{iθ}, z) of the solid torus is the one of the 3-sphere on the ray through (e^{iθ}, z); the braid runs around the axis with constant angular speed `w ≥ 1`. -/
def IsWindingKnot (w : ℕ) (W : ℝ → ℂ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  0 < w ∧ ∀ t : ℝ, ∃ r : ℝ, 0 < r ∧ (K 0 t : EuclideanSpace ℝ (Fin 4)) =
    r • !₂[Real.cos (w * t), Real.sin (w * t), (W t).re, (W t).im]

end Published2.SolidTorusBraid
