import Canon.Braid.Band
import Canon.Braid.Closure
import Canon.Knot.Sphere

/-!
# One-bridge braids

A one-bridge braid is a closed braid in a solid torus that lies on the boundary torus except for
one arc, the bridge, which crosses a meridian disc. It is given by three numbers: the number `w` of
strands, the number `b` of strands that the bridge crosses, and the number `t` of steps by which
the strands on the boundary torus are turned. In the standard solid torus of the 3-sphere it is a
knot of the 3-sphere.

## Main definitions

* `Published2.SolidTorusBraid.IsOneBridgeBraid w b t K`: the knot `K` of the 3-sphere is the
  one-bridge braid with the parameters `w`, `b` and `t`.
-/

open scoped Manifold
open Metric

namespace Published2.SolidTorusBraid

/-- The knot `K` of the 3-sphere is the one-bridge braid with `w` strands, bridge width `b` and
`t` twists: it is isotopic to the closure of the braid `(σ_b ⋯ σ_1) (σ_{w-1} ⋯ σ_1)^t` on `w`
strands. The factor `σ_{w-1} ⋯ σ_1` turns the strands on the boundary of the solid torus by one
step, and in the factor `σ_b ⋯ σ_1` one strand crosses `b` others. There is such a knot only if the
closure has one component.

See more: Gabai, 1-bridge braids in solid tori
Convention: any `0 ≤ b < w` and any integer `t` is allowed; `b = 0` and `b = w - 1` give the torus knots, which have no genuine bridge; a generator closes to a positive crossing; the library numbers the generators from 0; the solid torus is the complement of the braid axis in the 3-sphere. -/
def IsOneBridgeBraid (w b : ℕ) (t : ℤ)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  b < w ∧ ∃ K₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
    Braid.IsClosure (Braid.descendingSegment w 0 b * Braid.dualGarside w ^ t) K₀ ∧
      K₀.toSphere.IsotopicB K

end Published2.SolidTorusBraid
