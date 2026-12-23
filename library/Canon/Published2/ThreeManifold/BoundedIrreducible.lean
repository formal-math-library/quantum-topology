import Canon.Manifold3.Irreducible
import Canon.TopManifold.Basic
import Canon.TopManifold.Boundary
import Canon.TopManifold.Orientation

/-!
# Irreducible 3-manifolds with boundary

Every compact, connected, orientable and irreducible 3-manifold with non-empty boundary, other than
the ball, is a Haken manifold. This makes these manifolds the first case of the theory of Haken
manifolds.

## Main definitions

* `Published2.ThreeManifold.IsBoundedIrreducible M`: the hypothesis on the 3-manifold `M`.
-/

namespace Published2.ThreeManifold

/-- The space `M` is a **compact, connected, orientable, irreducible 3-manifold with non-empty
boundary**.

See more: lackenby-algorithms-3-manifold-theory p.27
Convention: the manifold is connected. -/
structure IsBoundedIrreducible (M : Type*) [TopologicalSpace M] : Prop where
  /-- The manifold is compact. -/
  compactSpace : CompactSpace M
  /-- The manifold is connected. -/
  connectedSpace : ConnectedSpace M
  /-- The space is a topological 3-manifold, possibly with boundary. -/
  isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M
  /-- The manifold has an orientation. -/
  nonempty_orientation : Nonempty (TopManifold.Orientation 3 M)
  /-- Every 2-sphere in the manifold bounds a ball. -/
  isIrreducible : Manifold3.IsIrreducible M
  /-- The boundary is not empty. -/
  nonempty_boundary : (TopManifold.boundary 3 M).Nonempty

end Published2.ThreeManifold
