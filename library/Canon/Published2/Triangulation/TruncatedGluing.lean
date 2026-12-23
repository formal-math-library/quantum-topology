/-
The space glued from truncated tetrahedra, its truncation triangles and its vertices.
-/
import Canon.Topology.Triangulation.Ideal

/-!
# Spaces glued from truncated tetrahedra

A partially ideal triangulation of a compact 3-manifold cuts it into finitely many tetrahedra,
glued along their faces in pairs, some of whose corners are cut off; the triangles left by the
cuts make up the boundary. With whole tetrahedra in place of the truncated ones the same gluing
gives a complex `K`, in which every truncation triangle is shrunk with its corner to a vertex.

## Main definitions

* `Published2.Triangulation.GluedSpace G`: the space glued from the truncated tetrahedra.
* `Published2.Triangulation.truncationTriangles G`: the part of this space that the truncation
  triangles make up.
* `Published2.Triangulation.IsIdealVertex G v`: the vertex `v` of the complex `K` is ideal.
* `Published2.Triangulation.interiorVertexCount T`: the number of interior vertices of a partially
  ideal triangulation `T`, those that are not truncated.
-/

namespace Published2.Triangulation

/-- The space glued from truncated tetrahedra: the quotient of the disjoint union of the
tetrahedra of `G`, each truncated at its ideal corners, by the affine identifications of their
faces in pairs, with the quotient topology. The triangles left by the truncation are glued to
nothing.

See more: detcherry-kalfagianni-yang-tv-volume p.9
See more: detcherry-kalfagianni-gromov-norm p.7
Convention: some, all or none of the corners may be truncated, corners that are glued being truncated together; the space need not be a manifold. -/
def GluedSpace (G : TruncatedTetrahedralGluing) : Type := G.Glued

instance (G : TruncatedTetrahedralGluing) : TopologicalSpace (GluedSpace G) :=
  inferInstanceAs (TopologicalSpace (Quot _))

/-- The point of the glued space that a point of one of the truncated tetrahedra gives. -/
def GluedSpace.mk (G : TruncatedTetrahedralGluing) (p : G.Pieces) : GluedSpace G :=
  Quot.mk _ p

/-- The union of the truncation triangles in the space glued from truncated tetrahedra: the points
that lie, in some tetrahedron, on the triangle left where an ideal corner was cut off. In a
partially ideal triangulation of a compact 3-manifold it is the boundary of the manifold.

See more: detcherry-kalfagianni-gromov-norm p.7
See more: detcherry-kalfagianni-yang-tv-volume p.9 -/
def truncationTriangles (G : TruncatedTetrahedralGluing) : Set (GluedSpace G) :=
  GluedSpace.mk G '' G.truncationTriangles

/-- The point `v` of the complex `K` glued from the whole tetrahedra is an ideal vertex: it is the
vertex that a truncated corner of some tetrahedron gives. All corners that are glued together at
`v` are then truncated, since corners that are glued are truncated together.

See more: thurston-gt3m-notes p.59
See more: detcherry-kalfagianni-gromov-norm p.7
Convention: only some of the vertices of `K` may be ideal; in the first source all of them are, and the 3-manifold is `K` without its ideal vertices instead of the truncated space. -/
def IsIdealVertex (G : TruncatedTetrahedralGluing) (v : G.toTetrahedralGluing.space) : Prop :=
  ∃ t a, G.truncated t a ∧ G.toTetrahedralGluing.vertex t a = v

/-- The number `|V|` of interior vertices of a partially ideal triangulation of a 3-manifold: of
the vertices that are not truncated, which are those that do not lie on the boundary. The
Turaev–Viro state sums are normalised by the factor `η ^ (2 |V|)`.

See more: detcherry-kalfagianni-gromov-norm p.8
See more: detcherry-kalfagianni-yang-tv-volume p.10 -/
noncomputable def interiorVertexCount {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : PartiallyIdealTriangulation M) : ℕ :=
  T.interiorVertices.ncard

end Published2.Triangulation
