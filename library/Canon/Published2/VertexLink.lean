import Canon.Lemmas.Links2.GluingFlag.Simplices
import Canon.Published3.Surface.FlagSurface

/-!
# The link of a vertex of a triangulation

In a triangulation of a 3-manifold or pseudo-manifold by glued tetrahedra, a small triangle that
cuts off a corner of a tetrahedron has its vertices on the three edges and its sides in the three
faces at this corner. At each vertex of the triangulation these triangles fit together to a closed
triangulated surface, the link of the vertex.

## Main definitions

* `Published2.VertexLink.FlagAt g v`: the flags of the triangulation at the vertex `v`.
* `Published2.VertexLink.link g v`: the link of the vertex `v`.
-/

namespace Published2.VertexLink

variable {τ : Type*} (g : TetrahedralGluing τ) (v : g.space)

/-- The flags of a gluing of tetrahedra whose vertex is `v`: a tetrahedron with a face of it, an
edge of the face and an end of the edge that lies at `v`. -/
abbrev FlagAt : Type _ :=
  {F : GluingFlag.Flag τ // g.vertex F.1 (F.2 0) = v}

/-- The **link** of the vertex `v` of a gluing of tetrahedra: the closed surface that is glued from
one small triangle in each corner of a tetrahedron at `v`. It is given by its flags. A flag of the
triangulation at `v` gives one of the link: its edge, face and tetrahedron contain a vertex, an edge
and a triangle of the link.

See more: rst-traversing-three-manifold p.11
Convention: for a point that is no vertex of the triangulation the link is empty. -/
def link : Published3.FlagSurface (FlagAt g v) where
  switch k := (GluingFlag.adjacent g k.succ).subtypePerm fun F => by
    rw [GluingFlag.vertex_eq_iff.2 (GluingFlag.Cell.mk_adjacent (Fin.succ_ne_zero k) F)]
  switch_switch k F := Subtype.ext (Function.Involutive.toPerm_involutive _ F.1)
  switch_comm F := Subtype.ext (Prod.ext rfl (mul_assoc _ F.1.2 _).symm)
  switch_zero_ne F h := GluingFlag.adjacent_ne 1 F.1 (congrArg Subtype.val h)
  switch_one_ne F h := GluingFlag.adjacent_ne 2 F.1 (congrArg Subtype.val h)
  switch_two_ne F h := by
    have h : GluingFlag.adjacent g 3 F.1 = GluingFlag.adjacent g 1 F.1 := congrArg Subtype.val h
    exact g.partner_ne (F.1.1, F.1.2 3) (Prod.ext (congrArg Prod.fst h :)
      ((g.vertexMap_self _).symm.trans (congrArg (fun F => F.2 3) h :)))

end Published2.VertexLink
