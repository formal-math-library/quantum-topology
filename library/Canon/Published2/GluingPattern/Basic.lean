/-
Tetrahedra glued along some of their faces.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Gluing patterns of tetrahedra

A part of a triangulated 3-manifold consists of tetrahedra some of whose faces are glued in pairs;
the other faces form its boundary.  When such a part is replaced by another one with the same
boundary, it has to be said which triangles of the two boundaries correspond, and how.  So the
triangles of the boundary are numbered here, and their vertices are labelled.

## Main definitions

* `Published2.GluingPattern τ β`: tetrahedra indexed by `τ`, glued along some of their faces, with
  the boundary triangles indexed by `β`.
-/

universe u v

namespace Published2

/-- The label opposite to a triangle of a gluing pattern: for the face of a tetrahedron that is
given by a vertex, this vertex, and for a triangle of the boundary the label `3`, so that `0`, `1`
and `2` are its vertices. -/
def GluingPattern.apex {τ : Type u} {β : Type v} : (τ × Fin 4) ⊕ β → Fin 4 :=
  Sum.elim Prod.snd fun _ => 3

/-- A *gluing pattern* of tetrahedra with boundary.  Its tetrahedra are indexed by `τ`; each is a
copy of the standard tetrahedron with the vertices `0, 1, 2, 3`, and `(t, a)` is the face of `t`
opposite to `a`.  Faces are glued in pairs by affine maps, given by bijections of the vertices.  The
faces that are left over form the boundary: each of them is glued in the same way to one of the
triangles indexed by `β`, which have the vertices `0, 1, 2`.  Two triangles of `β` may also be glued
to each other, with no tetrahedron between them, as happens outside a region whose own faces are
glued to each other.  Without boundary triangles this is the gluing of a closed triangulation
(`TetrahedralGluing`).

See more: rst-traversing-three-manifold p.11
See more: rst-traversing-three-manifold p.10
Convention: the boundary is parametrised by the triangles `β`, so that patterns with the same `β` can replace each other; a boundary triangle may also be glued to another one, with no tetrahedron between them; an edge may be glued to itself in reverse, as for `TetrahedralGluing` (against p.11). -/
structure GluingPattern (τ : Type u) (β : Type v) where
  /-- The triangle to which a triangle is glued. -/
  partner : (τ × Fin 4) ⊕ β → (τ × Fin 4) ⊕ β
  /-- The bijection of the labels by which a triangle is glued to its partner. -/
  vertexMap : (τ × Fin 4) ⊕ β → Equiv.Perm (Fin 4)
  /-- The partner of the partner of a triangle is that triangle. -/
  partner_partner : ∀ f, partner (partner f) = f
  /-- No triangle is glued to itself. -/
  partner_ne : ∀ f, partner f ≠ f
  /-- The three vertices of a triangle go to those of its partner, and the fourth label to the
  fourth. -/
  vertexMap_apex : ∀ f, vertexMap f (GluingPattern.apex f) = GluingPattern.apex (partner f)
  /-- The partner is glued back by the inverse bijection. -/
  vertexMap_partner : ∀ f, vertexMap (partner f) = (vertexMap f)⁻¹

end Published2
