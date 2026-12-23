/-
Layering one tetrahedron onto a triangulated polygon.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Layering steps

A layered triangulation is built by gluing on one tetrahedron after another.  The faces that are
exposed so far triangulate a polygon.  Two faces of the new tetrahedron cover two of these triangles
that have an edge in common, and its two other faces are exposed instead of them.  On the polygon
this is a diagonal flip.

## Main definitions

* `Published3.CoversFace g v X f`: the face `f` is glued onto one of the faces `X`.
* `Published3.IsLayeringStep g v X t Y`: layering the tetrahedron `t` turns the exposed faces `X`
  into `Y`.
-/

namespace Published3

variable {τ V : Type*} (g : TetrahedralGluing τ) (v : τ → Fin 4 → V)

/-- The face `f` of a tetrahedron *covers* one of the faces `X`: its partner is one of them, and
vertices that are glued to each other are the same vertex of the polygon. -/
def CoversFace (X : Set (τ × Fin 4)) (f : τ × Fin 4) : Prop :=
  g.partner f ∈ X ∧ ∀ b, b ≠ f.2 → v (g.partner f).1 (g.vertexMap f b) = v f.1 b

/-- One step of *layering* on a triangulated polygon: a new tetrahedron `t` is glued by two of its
faces onto two of the exposed triangles `X`, and its two other faces replace these, which gives the
exposed triangles `Y`.  The tetrahedron has four different vertices, so the two covered triangles
have exactly two vertices in common.  These are the ends of the diagonal that is flipped, and the
edge of `t` between its two glued faces lies on this diagonal.

The triangulation that is being built has the face pairings `g`, and `v t b` is the vertex of the
polygon at which the vertex `b` of the tetrahedron `t` lies.  The pair `(t, a)` is the face of `t`
opposite to its vertex `a`.

See more: ghrs-1-efficient-triangulations p.32
Convention: to be used for faces `X` that triangulate a polygon, where a diagonal is given by its two ends; the tetrahedra outside the pillow, to which `X` belongs at first, may have other vertices too. -/
def IsLayeringStep (X : Set (τ × Fin 4)) (t : τ) (Y : Set (τ × Fin 4)) : Prop :=
  (∀ a, (t, a) ∉ X) ∧ (v t).Injective ∧
    ∃ a a' : Fin 4, a ≠ a' ∧ CoversFace g v X (t, a) ∧ CoversFace g v X (t, a') ∧
      Y = (X \ {g.partner (t, a), g.partner (t, a')}) ∪ {y | y.1 = t ∧ y.2 ≠ a ∧ y.2 ≠ a'}

end Published3
