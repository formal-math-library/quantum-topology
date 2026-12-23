/-
Closed surfaces glued from triangles, in combinatorial form.
-/
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Gluings of triangles

Finitely many triangles whose sides are glued in pairs form a closed surface, orientable or not and
not necessarily connected.  A gluing records the pairs and how the ends of paired sides match.

## Main definitions

* `Published2.TriangleGluing τ`: a gluing of the sides, in pairs, of triangles indexed by `τ`.
* `Published2.TriangleGluing.CornerGlued`: two corners that meet by the gluing of one pair of sides.
* `Published2.TriangleGluing.Vertex`, `Published2.TriangleGluing.vertexAt`: the vertices of the
  surface, and the vertex at a corner of a triangle.
* `Published2.TriangleGluing.degree`: the number of corners at a vertex.
-/

universe u

namespace Published2

/-- A **gluing of triangles** indexed by `τ`: the triangles of a triangulated closed surface, with
the identifications of their sides.  Each `t : τ` stands for a triangle with the vertices `0, 1, 2`,
and the pair `(t, i)` for its side opposite the vertex `i`.  Every side is glued to exactly one
other side, its `partner`, which may belong to the same triangle.  The affine identification of the
two sides is given by `vertexMap`, a bijection of the vertices of the two triangles: it carries the
vertex opposite the side to the vertex opposite the partner, and so the two ends of the side to
those of the partner. The partner is glued back by the inverse.

See more: rst-traversing-three-manifold p.2
See more: rst-traversing-three-manifold p.11
Convention: the face pairings of p.11 one dimension lower; the source's gluings are those of finitely many triangles, and here `τ` may be any type; the surface need be neither orientable nor connected. -/
structure TriangleGluing (τ : Type u) where
  /-- The side to which a side is glued. -/
  partner : τ × Fin 3 → τ × Fin 3
  /-- The bijection of the vertices by which a side is glued to its partner. -/
  vertexMap : τ × Fin 3 → Equiv.Perm (Fin 3)
  /-- The sides are glued in pairs. -/
  partner_partner : ∀ s, partner (partner s) = s
  /-- No side is glued to itself. -/
  partner_ne : ∀ s, partner s ≠ s
  /-- The vertex opposite a side goes to the vertex opposite its partner. -/
  vertexMap_self : ∀ s, vertexMap s s.2 = (partner s).2
  /-- The partner is glued back by the inverse bijection. -/
  vertexMap_partner : ∀ s, vertexMap (partner s) = (vertexMap s)⁻¹

namespace TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

/-- Two corners of triangles are **glued along a side**: `(t, a)` is the corner of the triangle `t`
at its vertex `a`, and for one of the two sides `(t, i)` that end there, `i ≠ a`, the gluing of this
side to its partner carries the corner `c` to the corner `d`.

See more: rst-traversing-three-manifold p.2
Convention: one gluing of one pair of sides, so the relation is symmetric but need be neither reflexive nor transitive; the vertices of the surface are the classes of the equivalence relation that it generates. -/
def CornerGlued (c d : τ × Fin 3) : Prop :=
  ∃ i, i ≠ c.2 ∧ d = ((g.partner (c.1, i)).1, g.vertexMap (c.1, i) c.2)

/-- The **vertices** of the surface: the corners of the triangles, after the identifications that
the gluings of the sides make.

See more: rst-traversing-three-manifold p.12 -/
def Vertex : Type u := Quot g.CornerGlued

/-- The **vertex of the surface at a corner** `(t, a)` of a triangle: the image of the vertex `a` of
the triangle `t`.

See more: rst-traversing-three-manifold p.12 -/
def vertexAt (c : τ × Fin 3) : g.Vertex := Quot.mk _ c

/-- The **degree** of a vertex of the surface: the number of corners of triangles at the vertex.

See more: rst-traversing-three-manifold p.12
Convention: a triangle counts once for each of its corners at the vertex; for infinitely many corners, which finitely many triangles do not have, the value is `0`. -/
noncomputable def degree (v : g.Vertex) : ℕ := Nat.card {c : τ × Fin 3 // g.vertexAt c = v}

end TriangleGluing

end Published2
