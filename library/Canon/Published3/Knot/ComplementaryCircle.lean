/-
The great circle complementary to the standard one in the 3-sphere, and its solid torus.
-/
import Canon.Lemmas.Knot.SphereTube
import Canon.Lemmas.Knot.TubeTransfer

/-!
# The complementary great circle

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²`.  The complement of the great circle `z₂ = 0` is an
open solid torus, whose core is the great circle `z₁ = 0`: the unknot has a solid torus on either
side.

## Main definitions

* `Published3.complementaryCircle`: the great circle `z₁ = 0`.
* `Published3.complementaryTube`: the complement of the great circle `z₂ = 0`, as a tube of it.
-/

open scoped EuclideanSpace Manifold
open Metric

namespace Published3

/-- The **complementary great circle** of the 3-sphere, the curve `t ↦ (0, 0, cos t, sin t)`.  It is
the core of the solid torus that is left when a neighbourhood of the standard great circle
`t ↦ (cos t, sin t, 0, 0)` is removed.

See more: kegel-legendrian-knot-complement p.5
See more: kegel-legendrian-knot-complement p.26 -/
noncomputable def complementaryCircle :
    Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 :=
  Knot.SphereTube.greatCircle.rotate Manifold.swapPairs

/-- The **complement of the standard great circle** in the 3-sphere as an open solid torus: a tube
of the complementary great circle whose image is the whole complement.  In the coordinates of
`ℝ⁴ = ℂ²` it is `(t, w) ↦ (w, e^{it}) / √(1 + |w|²)`.

See more: kegel-legendrian-knot-complement p.5
Convention: a tube is parametrised by all of `S¹ × ℂ`, here onto the complement of the circle; the part `|w| ≤ 1` is the exterior of the standard tube of the great circle. -/
noncomputable def complementaryTube : Knot.Tube complementaryCircle :=
  (Knot.SphereTube.tube 0).rotate Manifold.swapPairs

end Published3
