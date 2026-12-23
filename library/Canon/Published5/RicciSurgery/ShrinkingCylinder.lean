/-
The round cylinder that shrinks by the Ricci flow.
-/
import Canon.Published5.RicciSurgery.Neck

/-!
# The shrinking cylinder

* `Published5.RicciSurgery.shrinkingCylinder s`: the round cylinder at the time `s ≤ 0`, when it
  shrinks by the Ricci flow and has scalar curvature one at the time `0`.
-/

namespace Published5.RicciSurgery

/-- The product of the line and the round two-sphere of scalar curvature `1 / (1 - s)`, in the
coordinates `y = exp (z / √2) ω` on `ℝ³` without the origin: `dz² + 2 (1 - s) dω²`. For `s ≤ 0` this
is the Ricci flow of the cylinder that has scalar curvature one at the time `0`.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, notation and terminology -/
noncomputable def shrinkingCylinder (s : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (1 - s) • cylinder y + (2 * s / ‖y‖ ^ 4) • (innerSL ℝ y).smulRight (innerSL ℝ y)

end Published5.RicciSurgery
