/-
The orientation of the standard surface in which twists along positive bands are left-handed.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.ClosedModelOrientation

/-!
# The orientation for left-handed twists of the standard surface

The standard surface is oriented by its collar, so that the horizontal projection of the upper
sheet is positive.  That twists along positive bands are then left-handed is proved in
`Canon.Surface.Wajnryb.Proofs.Relations.BandTwists`, which needs much more of the theory of
twists; the models of handlebodies use the orientation alone.

## Main definitions

* `Canon.StandardSurface.leftOrientation`: the orientation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction

variable {g : ℕ}

variable (g) in
/-- The orientation of the standard surface given by its collar. -/
def leftOrientation : Manifold.Orientation (𝓡 2) (Surface g) :=
  Manifold.Orientation.ofOther (StandardCollar.orientation g)

variable (g) in
/-- Read in the other part of the library it is the orientation given by the collar. -/
theorem toOther_leftOrientation :
    (leftOrientation g).toOther = StandardCollar.orientation g :=
  Manifold.Orientation.toOther_ofOther _

end Canon.StandardSurface

end
