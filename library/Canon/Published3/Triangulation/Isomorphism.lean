/-
Combinatorial isomorphisms of triangulations by glued tetrahedra.
-/
import Canon.Published2.FacePairing

/-!
# Isomorphic triangulations

Two triangulations by glued tetrahedra are combinatorially isomorphic when they differ only by the
names of the tetrahedra and of their vertices.

## Main definition

* `Published3.TriangulationIso T T'`: the combinatorial isomorphisms from `T` to `T'`.
-/

namespace Published3

open Published2.FacePairing TuraevViro

variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']

/-- A **combinatorial isomorphism** from the triangulation `T` to the triangulation `T'`, both by
glued tetrahedra: a bijection of the tetrahedra and, for every tetrahedron `t` of `T`, a bijection
of its four vertices with those of the corresponding tetrahedron of `T'`, such that ideal vertices
go to ideal vertices, glued sides go to glued sides and the gluing maps correspond.  A side is the
triangle opposite to a vertex, so the side `(t, a)` goes to the side `(tet t, vertex t a)`.

See more: coward-lackenby-upper-bound p.5
See more: standard notion (B. A. Burton, Face pairing graphs and 3-manifold enumeration)
Convention: the faces, edges and vertices of a triangulation by glued tetrahedra are classes of those of its tetrahedra, so the source's bijections between them are determined by these data; the two triangulated spaces may differ. -/
@[ext]
structure TriangulationIso (T : GluedTetrahedra M) (T' : GluedTetrahedra M') where
  /-- The bijection of the tetrahedra. -/
  tet : T.Tet ≃ T'.Tet
  /-- The vertex `a` of the tetrahedron `t` goes to the vertex `vertex t a` of `tet t`. -/
  vertex : T.Tet → Equiv.Perm (Fin 4)
  /-- Ideal vertices go to ideal vertices, and no others do. -/
  ideal_iff : ∀ t a, T'.ideal (tet t) (vertex t a) ↔ T.ideal t a
  /-- Glued sides go to glued sides. -/
  facePairing_eq : ∀ s, (facePairing T').partner (tet s.1, vertex s.1 s.2) =
    (tet ((facePairing T).partner s).1,
      vertex ((facePairing T).partner s).1 ((facePairing T).partner s).2)
  /-- Corresponding sides are glued by corresponding maps of the vertices. -/
  gluingMap_eq : ∀ s, (facePairing T').vertexMap (tet s.1, vertex s.1 s.2) =
    vertex ((facePairing T).partner s).1 * (facePairing T).vertexMap s * (vertex s.1)⁻¹

end Published3
