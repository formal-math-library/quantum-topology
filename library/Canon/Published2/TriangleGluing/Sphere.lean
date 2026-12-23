/-
Gluings of triangles that form a sphere.
-/
import Canon.Published2.TriangleGluing.Edge

/-!
# Triangulated spheres

## Main definitions

* `Published2.TriangleGluing.Adjacent`: two triangles with sides that are glued to each other.
* `Published2.TriangleGluing.IsSphere`: the surface glued from the triangles is a sphere.
-/

universe u

namespace Published2.TriangleGluing

variable {τ : Type u} (g : TriangleGluing τ)

/-- The triangles `t` and `t'` are **adjacent**: some side of `t` is glued to a side of `t'`. This
is the relation of having an edge in common in the dual graph, which has a vertex in each triangle
and an edge across each edge of the surface.

See more: bonahon-liu-quantum-teichmuller-representations p.6
Convention: a triangle is adjacent to itself when two of its own sides are glued to each other, which gives a loop of the dual graph. -/
def Adjacent (t t' : τ) : Prop := ∃ i, (g.partner (t, i)).1 = t'

/-- The surface glued from the triangles is a **sphere**: there are finitely many triangles, at
least one, any two of them are joined by a chain of adjacent triangles, and the Euler
characteristic, the number of vertices minus the number of edges plus the number of triangles, is
`2`.

See more: rst-traversing-three-manifold p.2
Convention: the sphere is recognised by the classification of closed surfaces, as the connected one of Euler characteristic `2`. -/
def IsSphere : Prop :=
  Finite τ ∧ Nonempty τ ∧ (∀ t t', Relation.ReflTransGen g.Adjacent t t') ∧
    (Nat.card g.Vertex : ℤ) - Nat.card g.Edge + Nat.card τ = 2

end Published2.TriangleGluing
