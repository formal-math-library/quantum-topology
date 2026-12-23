/-
Spanning surfaces made of triangles, in general position to a complex.
-/
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Polyhedral spanning surfaces in general position

To compare a spanning surface of a link with a diagram of the link, the surface is brought into
general position to the cells of the diagram, which also have the link in their boundary.  This file
states the condition for surfaces and cells that are made of simplices of a real vector space, in
the source a space of dimension three.

## Main definitions

* `Published3.Polyhedral.IsTransverse K P A`: the complexes `K` and `P` are transverse outside the
  set `A`.
* `Published3.Polyhedral.IsTransverseSpanningSurface K P L`: the complex `K` is a connected spanning
  surface of the link `L` that is transverse to the complex `P` away from the link.
-/

namespace Published3.Polyhedral

open Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The simplicial complexes `K` and `P` in the vector space `E` are **transverse**, or in general
position, outside the set `A`: whenever a simplex of `K` and a simplex of `P` have a point outside
`A` in common, the two simplices together span the space.

See more: standard textbooks -/
def IsTransverse (K P : SimplicialComplex ℝ E) (A : Set E) : Prop :=
  ∀ s ∈ K.faces, ∀ t ∈ P.faces, ∀ x ∉ A,
    x ∈ convexHull ℝ (s : Set E) → x ∈ convexHull ℝ (t : Set E) →
      affineSpan ℝ ((s : Set E) ∪ t) = ⊤

open scoped Classical in
/-- The simplicial complex `K` is a connected **spanning surface** of the link `L` in general
position to the complex `P`: a compact connected surface, made of finitely many triangles, whose
boundary is the link, and which is transverse to `P` away from the link.  So the link consists of
finitely many closed polygons.  For a link with a diagram, `P` is made of the cells of the diagram,
such as its two checkerboard surfaces.

See more: kindred-geometric-flyping p.19
See more: kindred-geometric-flyping p.4
See more: hass-lagarias-pippenger-complexity p.4
Convention: the vector space, of dimension three in the source, whose links lie in the sphere of it and a point at infinity, may have any dimension; the link is a non-empty set of points; the surface may be orientable or not; nothing is asked along the link, where surface and cells of a diagram always meet. -/
structure IsTransverseSpanningSurface (K P : SimplicialComplex ℝ E) (L : Set E) : Prop where
  /-- There are finitely many triangles, and they form a surface with boundary. -/
  isSurface : K.IsCombinatorialManifoldWithBoundary 2
  /-- The surface is connected. -/
  isConnected : IsConnected K.space
  /-- The link has a point. -/
  nonempty : L.Nonempty
  /-- The boundary of the surface is the link. -/
  space_boundary : (K.boundary 2).space = L
  /-- The surface is in general position to the complex `P` away from the link. -/
  isTransverse : IsTransverse K P L

end Published3.Polyhedral
