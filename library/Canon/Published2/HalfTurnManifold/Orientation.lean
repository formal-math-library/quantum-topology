/-
The standard orientation of the half-turn manifold.
-/
import Canon.Lemmas.Links2.HalfTurnManifold.Projection

/-!
# The orientation of the half-turn manifold

The half-turn manifold is the quotient of `ℝ³` by a group of motions that preserve the orientation
of `ℝ³`, so it is orientable.

## Main definitions

* `Published2.HalfTurnManifold.orientation`: its standard orientation.
-/

open scoped Manifold

noncomputable section

namespace Published2.HalfTurnManifold

/-- The **standard orientation** of the half-turn manifold: the only orientation for which the
projection from `ℝ³` with its standard orientation preserves orientations.

See more: standard textbooks -/
def orientation : Manifold.Orientation (𝓡 3) Space :=
  existsUnique_orientation.choose

end Published2.HalfTurnManifold
