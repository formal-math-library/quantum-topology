/-
Tests of the orientation of the Hantzsche–Wendt manifold.
-/
import Canon.Published2.HantzscheWendt.Orientation

/-!
# Tests of the orientation of the Hantzsche–Wendt manifold

The projection from `ℝ³` preserves orientations, and this determines the orientation, so that the
opposite orientation is another one.
-/

namespace Published2.HantzscheWendtSanity

open HantzscheWendt Manifold
open scoped Manifold

/-- The projection from `ℝ³` preserves orientations. -/
theorem preserves_proj : (Orientation.euclidean 3).Preserves orientation proj :=
  existsUnique_orientation.choose_spec.1

/-- The standard orientation is the only one for which the projection from `ℝ³` preserves
orientations. -/
theorem eq_orientation {o : Orientation (𝓡 3) Space}
    (h : (Orientation.euclidean 3).Preserves o proj) : o = orientation :=
  existsUnique_orientation.choose_spec.2 o h

/-- The projection from `ℝ³` does not preserve orientations if the orientation is reversed. -/
theorem not_preserves_neg : ¬ (Orientation.euclidean 3).Preserves (-orientation) proj := fun h =>
  (preserves_proj 0).not_neg (h 0)

end Published2.HantzscheWendtSanity
