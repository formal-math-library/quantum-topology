/-
Closed orientable irreducible 3-manifolds.
-/
import Canon.Manifold3.Irreducible
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation

/-!
# Closed orientable irreducible 3-manifolds

Jaco and Oertel decide for these 3-manifolds whether they are Haken.

## Main definition

* `Published3.IsClosedIrreducible M`: the space `M` is a connected, closed, orientable, irreducible
  3-manifold.
-/

namespace Published3

/-- The space `M` is a connected, closed, orientable and **irreducible** 3-manifold: every embedded
2-sphere in `M` bounds a 3-ball.  A manifold of this kind is Haken if it contains an orientable
incompressible surface other than a sphere, and there is an algorithm that decides this.

See more: afw-3-manifold-groups p.7; lackenby-algorithms-3-manifold-theory p.15
Convention: 3-manifolds are connected. -/
structure IsClosedIrreducible (M : Type*) [TopologicalSpace M] : Prop where
  isClosedManifold : TopManifold.IsClosedManifold 3 M
  connectedSpace : ConnectedSpace M
  orientable : Nonempty (TopManifold.Orientation 3 M)
  isIrreducible : Manifold3.IsIrreducible M

end Published3
