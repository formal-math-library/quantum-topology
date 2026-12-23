/-
The orientation of the twice-punctured disc inherited from the plane.
-/
import Canon.Skein.TwicePuncturedDisc
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Topology.Sets.Opens

/-!
# The orientation of the twice-punctured disc

The interior of the twice-punctured disc is an open subset of the plane, and the Kauffman
bracket skein algebra of a surface depends on an orientation of the surface.  The orientation
used for the twice-punctured disc is the one that its interior inherits from the standard
orientation of the plane.

## Main definitions

* `Skein.TwicePuncturedDisc.orientation`: the orientation of the interior of the twice-punctured
  disc.
-/

open scoped Manifold
open TopologicalSpace

noncomputable section

namespace Skein.TwicePuncturedDisc

/-- The orientation of the interior of the twice-punctured disc as an open subset of the plane:
every tangent space is the plane, with the orientation in which the standard basis `e₀, e₁` is
positive, so that the counterclockwise direction of rotation is the positive one.

See more: standard textbooks
Convention: the plane has the orientation of its standard basis in the usual order, and an open subset of an oriented manifold has the orientation for which the inclusion preserves orientation. -/
def orientation : Manifold.Orientation (𝓡 2) (Opens.interior twicePuncturedDisc) :=
  (Manifold.Orientation.euclidean _).restrictOpens (Opens.interior twicePuncturedDisc)

end Skein.TwicePuncturedDisc
