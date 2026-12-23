/-
Two-sided surfaces made of faces of a gluing of polyhedra.
-/
import Canon.Published3.PolyhedralGluing.Basic

/-!
# Two-sided surfaces

A surface in a 3-manifold is two-sided if one can tell its two sides apart along all of it. A
manifold can be cut along such a surface, and then has two copies of it in its boundary.

* `Published3.PolyhedralGluing.TwoSidedSurface`: a two-sided surface made of faces, and its sides.
-/

namespace Published3.PolyhedralGluing

/-- A **two-sided surface** in the manifold of a gluing of polyhedra that is made of glued faces,
together with a choice of its positive side.

The polyhedra at an edge divide its neighbourhood into wedges. For an edge of the surface, `side d`
tells whether the wedge of the polyhedron at the dart `d` lies on the positive side. This changes at
the faces of the surface and at no other face, and it is constant along every face of the surface.

Original citation: Hempel, 3-Manifolds.
See more: standard notion (Schleimer, MA4J2 Three Manifolds, lecture notes 2011, week 3, Definition 7.1)
Convention: `faces` holds the darts of the faces of the surface, of both polyhedra at each. The surface may touch itself along edges and at vertices, and away from its edges `side` has no meaning. -/
structure TwoSidedSurface {D : Type*} [Finite D] (G : PolyhedralGluing D) where
  /-- The darts of the faces of the surface. -/
  faces : Set D
  /-- Whether the polyhedron lies on the positive side of the surface near the edge of the dart. -/
  side : D → Bool
  side_flip (d : D) : side (G.flip d) = side d
  side_glue (d : D) : side (G.glue d) ≠ side d ↔ d ∈ faces
  next_mem {d : D} : d ∈ faces → G.next d ∈ faces
  side_next {d : D} : d ∈ faces → side (G.next d) = side d

end Published3.PolyhedralGluing
