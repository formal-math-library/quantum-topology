import Canon.RelativeModular.Spherical.HTriangulation

/-!
# The star of a vertex of a triangulation by glued tetrahedra

The open star of a vertex of a triangulation is the union of the interiors of the simplices that
have this vertex: of the vertex itself and of the edges, the faces and the tetrahedra at it. Here
the triangulation is given by glued tetrahedra and the vertex by its point of the triangulated
space.

## Main definition

* `Published2.GluedStar.openStar T p`: the open star of the vertex `p`.
-/

namespace Published2.GluedStar

variable {M : Type*} [TopologicalSpace M] (T : TuraevViro.GluedTetrahedra M) (p : M)

/-- The corners of tetrahedra at the point `p`: the pairs of a tetrahedron and a vertex of it that
lies at `p`. An ideal vertex is cut off and lies at no point. -/
def corners : Set (T.Tet × Fin 4) :=
  {c | ∃ x : TuraevViro.truncatedTetrahedron (T.ideal c.1),
    (x : Fin 4 → ℝ) = Pi.single c.2 1 ∧ T.tetrahedronMap c.1 x = p}

/-- The **open star** of a vertex `p` of a triangulation of `M`: the union of `τ - ∂τ` over the
simplices `τ` that have `p` as a vertex. A simplex is given by a set `s` of vertices of a
tetrahedron. Its points outside its boundary are those whose barycentric coordinates are positive at
the vertices in `s` and zero at the others.

See more: neumann-extended-bloch-group p.10
Convention: the closed simplices need not embed, as in the quasi-simplicial complexes on the page; ideal vertices are cut off; if `p` is no vertex the star is empty. -/
def openStar : Set M :=
  {x | ∃ t, ∃ s : Finset (Fin 4), (∃ a ∈ s, (t, a) ∈ corners T p) ∧
    ∃ y : TuraevViro.truncatedTetrahedron (T.ideal t),
      (∀ b, 0 < (y : Fin 4 → ℝ) b ↔ b ∈ s) ∧ T.tetrahedronMap t y = x}

end Published2.GluedStar
