/-
Closed orientable surfaces in 3-manifolds.
-/
import Canon.Manifold3.TwoSided
import Canon.TopManifold.Closed
import Canon.TopManifold.Orientation

/-!
# Closed orientable surfaces in 3-manifolds

The second homology of an oriented 3-manifold is carried by closed orientable surfaces, and many
3-manifolds are studied by cutting them along such surfaces.  The surface is a subset of the
3-manifold, and to cut along it one asks for a product neighbourhood.

## Main definition

* `Published2.ThreeManifold.IsClosedOrientableSurface S`: the subset `S` of a 3-manifold is a closed
  orientable two-sided surface.
-/

universe u

namespace Published2.ThreeManifold

/-- The subset `S` of a 3-manifold `M` is a **closed orientable two-sided surface** in `M`: with the
subspace topology it is a compact surface without boundary, it has an orientation, and it has a
product neighbourhood in `M`, with `S` as its middle level.

The surface need not be connected.  It lies in the interior of `M`, because a point on the boundary
of `M` has no such neighbourhood.

Original citation: Hempel, 3-Manifolds.
See more: standard notion (Ananthakrishna, Conway, Ergen, Kosanović, Kremer, Nonino, Powell, Ray and Ruppik,
Topological manifolds (lecture notes), Definition 6.4)
Convention: surfaces are topological, and locally flat because of the product neighbourhood; the empty subset is such a surface; no orientation is chosen; `M` may be any space. -/
structure IsClosedOrientableSurface {M : Type u} [TopologicalSpace M] (S : Set M) : Prop where
  /-- `S` is a compact surface without boundary. -/
  isClosedManifold : TopManifold.IsClosedManifold 2 S
  /-- `S` has an orientation. -/
  orientable : Nonempty (TopManifold.Orientation 2 S)
  /-- `S` has a product neighbourhood. -/
  isTwoSided : Manifold3.IsTwoSided S

end Published2.ThreeManifold
