/-
Relative h-cobordisms.
-/
import Canon.Published3.Manifold3.ProductRegion
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Mathlib.Topology.Homotopy.Equiv

/-!
# Product ends

A manifold with the product ends `P` and `Q` is a relative h-cobordism between them: up to homotopy
it is a product of `P` with an interval.  Stallings recognises products `P × [0, 1]` among the
irreducible 3-manifolds in this way.

## Main definition

* `Published3.HasProductEnds n P Q`: a compact manifold is a relative h-cobordism between the
  `n`-manifolds `P` and `Q` in its boundary.
-/

namespace Published3

open TopManifold
open scoped ContinuousMap

/-- The compact manifold with boundary `N`, of dimension `n + 1`, has the **product ends** `P` and
`Q`: it is a relative h-cobordism between them.

* The boundary of `N` is decomposed into the `n`-manifolds with boundary `P` and `Q` and a product
  region from the boundary of `P` to the boundary of `Q`.
* The inclusions of `P` and of `Q` in `N` are homotopy equivalences.

The ends are disjoint, and by invariance of domain they are compact.

See more: standard notion (relative h-cobordism between compact surfaces with boundary)
Convention: topological manifolds of any dimension, with `n ≥ 1`; the surfaces `P` and `Q` are compact because `N` is, by invariance of domain; the cobordism between their boundaries is a product, so that closed surfaces `P` and `Q` make up the whole boundary. -/
structure HasProductEnds (n : ℕ) [NeZero n] {N : Type*} [TopologicalSpace N] (P Q : Set N) :
    Prop where
  /-- The space is compact. -/
  compactSpace : CompactSpace N
  /-- It is a manifold with boundary. -/
  isManifold : IsTopologicalManifold (n + 1) N
  /-- The first end is a manifold with boundary. -/
  isManifold_left : IsTopologicalManifold n P
  /-- The second end is a manifold with boundary. -/
  isManifold_right : IsTopologicalManifold n Q
  /-- Each end meets the rest of the boundary, the other end and a product region between the
  boundaries of both, in its own boundary. -/
  exists_region : ∃ V, IsProductRegion V ((↑) '' boundary n P) ((↑) '' boundary n Q) ∧
    P ∪ V ∪ Q = boundary (n + 1) N ∧
    P ∩ (V ∪ Q) = (↑) '' boundary n P ∧ Q ∩ (V ∪ P) = (↑) '' boundary n Q
  /-- The inclusion of the first end is a homotopy equivalence. -/
  exists_equiv_left : ∃ e : P ≃ₕ N, ⇑e = ((↑) : P → N)
  /-- The inclusion of the second end is a homotopy equivalence. -/
  exists_equiv_right : ∃ e : Q ≃ₕ N, ⇑e = ((↑) : Q → N)

end Published3
