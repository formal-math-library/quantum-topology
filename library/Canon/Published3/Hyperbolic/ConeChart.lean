/-
Cylindrical coordinates about the singular locus of a hyperbolic cone manifold.
-/
import Canon.Hyperbolic.ConeManifold

/-!
# Hyperbolic cones in cylindrical coordinates

About a geodesic of hyperbolic 3-space one has cylindrical coordinates `(r, θ, ζ)`: the distance `r`
from the geodesic, the angle `θ` about it and the height `ζ` along it.  If the angle is measured
modulo `α` instead of `2π`, a neighbourhood of a point of the geodesic becomes a hyperbolic cone
with the cone angle `α`.

When `θ` runs over all real numbers, the coordinates describe the cone of infinite angle.  So a ball
of a hyperbolic cone manifold about a singular point is the quotient of a ball of this cone by the
rotations through the multiples of the cone angle.

## Main definitions

* `Published3.Hyperbolic.IsConeChart`: cylindrical coordinates on a ball about a singular point.
-/

noncomputable section

namespace Published3.Hyperbolic

open Real _root_.Hyperbolic

/-- The cylindrical coordinates `(r, θ, ζ)` of the ball of radius `ε` about the point of the axis at
the height `0`.  The hyperbolic cosine of the distance from this point is `cosh r * cosh ζ`. -/
def coordinateBall (ε : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ cosh p.1 * cosh p.2.2 < cosh ε}

/-- The point with the cylindrical coordinates `(r, θ, ζ)` in the model cone of cone angle `α`,
which is `ℂ × ℝ` with the distance `IsConeManifold.coneDist α`. -/
def conePoint (α : ℝ) (p : ℝ × ℝ × ℝ) : ℂ × ℝ :=
  (p.1 * Complex.exp ((2 * π * p.2.1 / α : ℝ) * Complex.I), p.2.2)

/-- The ball of radius `ε` about the point `y` of a metric space `Y` is a **hyperbolic cone** with
the cone angle `α`, and `P` gives its cylindrical coordinates: `P (r, θ, ζ)` is the point at the
distance `r` from the axis of the cone, at the angle `θ` about it and at the height `ζ` along it.
The angle is any real number, and is measured modulo `α`; the point `y` is the one at the height `0`
of the axis; the axis consists of the points of the ball that lie in `Sing`, the singular locus.

See more: purcell-hyperbolic-knot-theory p.120
Convention: the distance of two points is that of the metric `dr² + sinh² r dθ² + cosh² r dζ²`, as in `IsConeManifold`; only the values of `P` at the coordinates of the ball matter. -/
def IsConeChart {Y : Type*} [MetricSpace Y] (Sing : Set Y) (α : ℝ) (y : Y) (ε : ℝ)
    (P : ℝ × ℝ × ℝ → Y) : Prop :=
  0 < α ∧ 0 < ε ∧ P (0, 0, 0) = y ∧ P '' coordinateBall ε = Metric.ball y ε ∧
    (∀ p ∈ coordinateBall ε, ∀ q ∈ coordinateBall ε,
      dist (P p) (P q) = IsConeManifold.coneDist α (conePoint α p) (conePoint α q)) ∧
    ∀ p ∈ coordinateBall ε, P p ∈ Sing ↔ p.1 = 0

end Published3.Hyperbolic

end
