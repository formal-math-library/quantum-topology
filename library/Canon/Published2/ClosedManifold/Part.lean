/-
Open and closed parts of a closed oriented manifold.
-/
import Canon.Lemmas.Bordism.Components
import Mathlib.Topology.Sets.Closeds

/-!
# Parts of a closed oriented manifold

## Main definitions

* `Published2.ClosedManifold.part M U`: the open and closed subset `U` of the closed oriented
  manifold `M`, as a closed oriented manifold.
-/

noncomputable section

namespace Published2.ClosedManifold

open BordismB

/-- An open and closed subset `U` of a closed oriented manifold `M`, for instance a connected
component, as a closed oriented manifold of the same dimension: an open submanifold of `M` with
the orientation that it inherits.

See more: standard textbooks -/
def part {m : ℕ} (M : ClosedOrientedManifold m) (U : TopologicalSpace.Clopens M.carrier) :
    ClosedOrientedManifold m :=
  M.restrictOpens U.toOpens U.isClopen.isClosed

end Published2.ClosedManifold
