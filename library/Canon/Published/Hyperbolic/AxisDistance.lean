import Canon.Hyperbolic.HyperbolicManifold
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The distance to the vertical axis

In the upper half-space model of hyperbolic space the points above the origin of the boundary form
the geodesic from `0` to `∞`. The distance `r` from this geodesic is the first of the cylindrical
coordinates `(r, θ, ζ)` around it.

## Main definitions

* `Published.Hyperbolic.verticalAxis n`: the geodesic from `0` to `∞`.
* `Published.Hyperbolic.axisDist x`: the distance from the point `x` to this geodesic.
-/

noncomputable section

open Hyperbolic (HalfSpaceModel)

namespace Published.Hyperbolic

/-- The geodesic from `0` to `∞` in the upper half-space model of hyperbolic space of dimension
`n + 1`: the vertical half-line of the points above the origin of the boundary, whose coordinates
`x₀, …, xₙ₋₁` vanish.

See more: purcell-hyperbolic-knot-theory p.120 -/
def verticalAxis (n : ℕ) : Set (HalfSpaceModel n) :=
  {x | ∀ i : Fin n, x.1 i.castSucc = 0}

/-- The hyperbolic distance `r` from a point `x` of the upper half-space to the geodesic from `0` to
`∞`, one of the cylindrical coordinates around this geodesic. Its hyperbolic cosine is the quotient
of the Euclidean norm of `x` by the height of `x`.

See more: purcell-hyperbolic-knot-theory p.120 -/
def axisDist {n : ℕ} (x : HalfSpaceModel n) : ℝ :=
  Metric.infDist x (verticalAxis n)

end Published.Hyperbolic

end
