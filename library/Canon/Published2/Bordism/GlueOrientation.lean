/-
The orientation of the gluing of two oriented bordisms.
-/
import Canon.Bordism.Glue

/-!
# The orientation of a gluing

Oriented bordisms `W₁` from `M` to `N` and `W₂` from `N` to `P` are glued along `N`.  The glued
manifold has exactly one orientation that restricts to the given orientations of the two pieces.

## Main definitions

* `Published2.Bordism.glueOrientation W₁ W₂`: that orientation.
-/

noncomputable section

namespace Published2.Bordism

open scoped Manifold ContDiff
open BordismB

variable {m : ℕ} {M N P : ClosedOrientedManifold m}

/-- The **orientation of the gluing** of two oriented bordisms, `W₁` from `M` to `N` and `W₂` from
`N` to `P`: the orientation of the glued manifold which extends the orientations of both `W₁` and
`W₂`.

See more: standard textbooks -/
def glueOrientation (W₁ : BordismB M N) (W₂ : BordismB N P) :
    Manifold.Orientation (𝓡∂ (m + 1)) (GlueCarrier W₁ W₂) :=
  BordismB.glueOrientation W₁ W₂

end Published2.Bordism
