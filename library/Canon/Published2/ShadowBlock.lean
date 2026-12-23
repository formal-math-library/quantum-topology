/-
The truncated tetrahedra that make up the complement of a fundamental shadow link.
-/
import Canon.Topology.Knot.FundamentalShadowLink.Basic

/-!
# The pieces of the complement of a fundamental shadow link

The closed manifold that contains a fundamental shadow link is made of truncated tetrahedra, two for
each vertex of the graph, glued along their faces and truncation faces.  The link is the union of
their edges.  So the complement of the link is made of truncated tetrahedra without their edges.

The truncated tetrahedron is given in barycentric coordinates `p₀, …, p₃` of a tetrahedron, each of
which is at most `2/3`.

## Main definitions

* `Published2.ShadowBlock.hexagon j`: the face opposite the corner `j`, where `p j = 0`.
* `Published2.ShadowBlock.triangle i`: the truncation face at the corner `i`, where `p i = 2/3`.
* `Published2.ShadowBlock.openPiece`: the truncated tetrahedron without its edges, a set of points
  of the truncated tetrahedron.
* `Published2.ShadowBlock.Complement D`: the complement of the fundamental shadow link `D`.
-/

namespace Published2.ShadowBlock

open FundamentalShadowLink (Block)

/-- The face of the truncated tetrahedron opposite the corner `j`, a hexagon.

See more: costantino-6j-hyperbolic-volume p.4
See more: standard notion (truncated tetrahedra of triangulated 3-manifolds)
Convention: the faces are those of a Euclidean truncated tetrahedron, the topological model of the hyperbolic ones. -/
def hexagon (j : Fin 4) : Set Block :=
  {p | p.1 j = 0}

/-- The truncation face of the truncated tetrahedron at the corner `i`, a triangle.

See more: costantino-6j-hyperbolic-volume p.4
See more: standard notion (truncated tetrahedra of triangulated 3-manifolds)
Convention: the truncation faces are those of a Euclidean truncated tetrahedron, the topological model of the hyperbolic ones. -/
def triangle (i : Fin 4) : Set Block :=
  {p | p.1 i = 2 / 3}

/-- The truncated tetrahedron without its edges: the points that lie in one face at most.

See more: costantino-6j-hyperbolic-volume p.4
See more: standard notion (truncated tetrahedra of triangulated 3-manifolds)
Convention: the edges are the six edges of the tetrahedron, which are the edges of dihedral angle `0` in the ideal octahedron; the sides of the truncation faces stay. -/
def openPiece : Set Block :=
  {p | ∀ i j, p ∈ hexagon i → p ∈ hexagon j → i = j}

/-- The complement `N \ L` of a fundamental shadow link `L` in the closed 3-manifold `N`.

See more: costantino-6j-hyperbolic-volume p.6 -/
def Complement {g : ℕ} (D : FundamentalShadowLink g) : Type :=
  ↥D.linkᶜ

instance {g : ℕ} (D : FundamentalShadowLink g) : TopologicalSpace (Complement D) :=
  inferInstanceAs (TopologicalSpace ↥D.linkᶜ)

end Published2.ShadowBlock
