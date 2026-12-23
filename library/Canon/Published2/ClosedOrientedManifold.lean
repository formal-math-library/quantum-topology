/-
The empty manifold and the disjoint union of closed oriented manifolds.
-/
import Canon.Bordism.Monoidal

/-!
# The empty manifold and the disjoint union

The two operations on closed oriented manifolds of one dimension that become zero and addition in
oriented bordism.  The manifolds are those of `BordismB.ClosedOrientedManifold`.

## Main definitions

* `Published2.ClosedOrientedManifold.empty d`: the empty manifold of dimension `d`.
* `Published2.ClosedOrientedManifold.disjointUnion M N`: the disjoint union of `M` and `N`.
-/

noncomputable section

namespace Published2.ClosedOrientedManifold

/-- The **empty manifold** of dimension `d`: the empty set, which is a closed oriented manifold of
every dimension.

See more: freed-remarks-chern-simons p.11 -/
def empty (d : ℕ) : BordismB.ClosedOrientedManifold d :=
  BordismB.ClosedOrientedManifold.empty d

/-- The **disjoint union** of two closed oriented manifolds `M` and `N` of the same dimension: the
topological sum of the two spaces with the charts of both, oriented as `M` on the part `M` and as
`N` on the part `N`.

See more: standard textbooks -/
def disjointUnion {d : ℕ} (M N : BordismB.ClosedOrientedManifold d) :
    BordismB.ClosedOrientedManifold d :=
  M.sum N

end Published2.ClosedOrientedManifold
