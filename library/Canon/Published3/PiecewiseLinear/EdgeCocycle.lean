/-
Simplicial 1-cocycles on a complex of glued tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Simplicial 1-cocycles on glued tetrahedra

A cochain of degree `1` on a space glued from tetrahedra gives a value to each oriented edge of each
tetrahedron. The cocycles and the coboundaries among them are defined here.

## Main definitions

* `IsEdgeCocycle`: the 1-cocycles.
* `IsExactCocycle`: the 1-coboundaries.
-/

universe u v

namespace Published3

/-- The values `c t i j` on the oriented edges of the tetrahedra, from the corner `i` to the corner
`j` of `t`, are a simplicial 1-cocycle on the space of the gluing: the values add up along the
edges of each triangle, and edges that are glued together have the same value.

See more: standard textbooks
Convention: the degenerate triangles give `c t i i = 0` and `c t j i = -c t i j`. -/
structure IsEdgeCocycle {τ : Type u} {A : Type v} [AddCommGroup A] (g : TetrahedralGluing τ)
    (c : τ → Fin 4 → Fin 4 → A) : Prop where
  /-- The value of one edge of a triangle is the sum of the values of the other two. -/
  add_eq : ∀ t i j k, c t i j + c t j k = c t i k
  /-- The edges of a face have the values of the edges to which they are glued. -/
  glue_eq : ∀ (f : τ × Fin 4) (i j : Fin 4), i ≠ f.2 → j ≠ f.2 →
    c (g.partner f).1 (g.vertexMap f i) (g.vertexMap f j) = c f.1 i j

/-- The cochain `c` on the oriented edges is a coboundary: its value on every edge is the
difference of the values at the two ends of a function on the vertices of the gluing, that is, of a
function on the corners of the tetrahedra with equal values at corners that are glued together.

See more: standard textbooks
Convention: the value on the edge from `i` to `j` is the value at `j` minus the value at `i`. -/
def IsExactCocycle {τ : Type u} {A : Type v} [AddCommGroup A] (g : TetrahedralGluing τ)
    (c : τ → Fin 4 → Fin 4 → A) : Prop :=
  ∃ h : τ → Fin 4 → A,
    (∀ (f : τ × Fin 4) (i : Fin 4), i ≠ f.2 → h (g.partner f).1 (g.vertexMap f i) = h f.1 i) ∧
      ∀ t i j, c t i j = h t j - h t i

end Published3
