import Canon.Published2.Pseudomanifold.Basic
import Canon.Published2.SimplicialDeletion
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Cones over closed surfaces

The star of a vertex of a triangulated three-manifold is the cone over a sphere.  The cones over the
other closed surfaces are the simplest complexes that are three-manifolds except at one point.

## Main definitions

* `Published2.IsConeOverSurface K v`: the complex `K` is the cone with apex `v` over a connected
  closed surface.
-/

namespace Published2

open Geometry SimplicialDeletion

/-- The simplicial complex `K` is a *cone over a closed surface* with *apex* `v`: the simplices of
`K` that do not have the vertex `v`, which form the *base*, triangulate a connected closed surface,
and each of them spans a simplex of `K` together with `v`.  So `K` has finitely many simplices, and
`K` without the point `v` is a three-manifold with the surface as its boundary.

See more: standard textbooks -/
structure IsConeOverSurface {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : SimplicialComplex ℝ E) (v : E) : Prop where
  /-- Every simplex of the base spans a simplex together with the apex. -/
  insert_mem : ∀ s ∈ (deletion K v).faces, insert v s ∈ K.faces
  /-- The base is a closed surface. -/
  isCombinatorialManifold : (deletion K v).IsCombinatorialManifold 2
  /-- The base is connected: any two triangles are joined by triangles that share edges. -/
  isStronglyConnected :
    Pseudomanifold.IsStronglyConnected (deletion K v).toPreAbstractSimplicialComplex 2

end Published2
