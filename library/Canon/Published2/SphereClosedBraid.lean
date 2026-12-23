/-
The closure of a geometric braid in the 3-sphere.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Closed braids in the 3-sphere

The 3-sphere is the unit sphere of `ℂ² = ℝ⁴`, with `z₁ = x₀ + x₁ i` and `z₂ = x₂ + x₃ i`.  The
complement of the circle `z₁ = 0` is filled by pages, the open half great spheres
`arg z₁ = 2πt`.  Each page is a plane with the coordinate `z₂ / |z₁|`, and a geometric braid in
`ℂ × [0, 1]` closes up when its slice at the time `t` is laid on the page of the angle `2πt`.

## Main definitions

* `Published2.SphereClosedBraid.closedBraid X`: the closed braid of the geometric braid `X`, with
  the axis `z₁ = 0`.
-/

open Real

namespace Published2.SphereClosedBraid

/-- **The closed braid in the 3-sphere** that is the closure of a geometric braid `X` in
`ℂ × [0, 1]`, as a set of points of the unit sphere of `ℂ² = ℝ⁴`.  The braid is drawn once around
the circle `z₁ = 0`, its axis: the point `(w, t)` of `X` goes to the point of the sphere in the
direction of `(e^{2πit}, w)`, so that the top and the bottom of the braid come together at the
angle `0` and its strands close up.

See more: birman-brendle-braids-survey p.12
Convention: the strands run counterclockwise about the axis as time increases; the page of the angle `2πt` has the coordinate `w = z₂ / |z₁|`, and `(Re w, Im w, t)` is positive in the sphere as the boundary of the ball; `X` is any subset, and a braid with the same ends at the times `0` and `1` gives a link. -/
def closedBraid (X : Set (ℂ × unitInterval)) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  {x | ∃ p ∈ X, √(1 + ‖p.1‖ ^ 2) • (x : EuclideanSpace ℝ (Fin 4)) =
    !₂[cos (2 * π * p.2), sin (2 * π * p.2), p.1.re, p.1.im]}

end Published2.SphereClosedBraid
