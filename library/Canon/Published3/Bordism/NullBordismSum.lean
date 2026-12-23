/-
Disjoint unions of compact oriented manifolds with outgoing boundary.
-/
import Canon.Bordism.Monoidal

/-!
# Disjoint union of null-bordisms

A compact oriented manifold with boundary `N` is a bordism from the empty manifold to `N`.  The
disjoint union of two such manifolds has the disjoint union of the two boundaries as boundary, and
is again a bordism from the empty manifold.

## Main definitions

* `Published3.nullBordismSum W W'`: the disjoint union of `W` and `W'`, a bordism from the empty
  manifold.
-/

noncomputable section

namespace Published3

open BordismB BordismB.ClosedOrientedManifold

/-- The **disjoint union** `W ⊔ W'` of two compact oriented manifolds with boundaries `N` and `N'`,
as a bordism from the empty manifold to `N ⊔ N'`: the disjoint union of the two bordisms, with its
source `∅ ⊔ ∅` read as `∅`.

See more: carqueville-runkel-introductory-lectures-tqft p.10
See more: atiyah-tqft-1988 p.5 -/
def nullBordismSum {m : ℕ} {N N' : ClosedOrientedManifold m} (W : BordismB (empty m) N)
    (W' : BordismB (empty m) N') : BordismB (empty m) (N.sum N') :=
  (W.sum W').relabelIn (emptySum (empty m)).symm (preserves_symm _ (preserves_emptySum _))

end Published3
