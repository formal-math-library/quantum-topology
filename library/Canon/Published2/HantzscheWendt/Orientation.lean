/-
The standard orientation of the Hantzsche–Wendt manifold.
-/
import Canon.Lemmas.Links2.HantzscheWendt.Projection

/-!
# The orientation of the Hantzsche–Wendt manifold

The elements of the Hantzsche–Wendt group preserve the orientation of `ℝ³`, so the Hantzsche–Wendt
manifold is orientable.

## Main definitions

* `Published2.HantzscheWendt.orientation`: its standard orientation.
-/

open scoped Manifold

noncomputable section

namespace Published2.HantzscheWendt

/-- The **standard orientation** of the Hantzsche–Wendt manifold: the only orientation for which the
projection from `ℝ³` with its standard orientation preserves orientations.

See more: standard textbooks -/
def orientation : Manifold.Orientation (𝓡 3) Space :=
  existsUnique_orientation.choose

end Published2.HantzscheWendt
