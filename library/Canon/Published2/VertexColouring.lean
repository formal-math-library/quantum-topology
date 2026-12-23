import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Colourings of the vertices of a triangulation

In a triangulation by glued tetrahedra two vertices of one tetrahedron may be glued to each other.
This is excluded if the vertices have a proper colouring. Then each tetrahedron is known by the
colours of its four vertices, and it is enough to say which faces are glued to each other: their
vertices are glued by colour.

## Main definition

* `Published2.VertexColouring.IsProperColouring g c`: the colours `c` are a proper colouring of the
  vertices of the triangulation `g`.
-/

namespace Published2.VertexColouring

variable {τ V : Type*}

/-- The colours `c t a` of the vertices `a` of the tetrahedra `t` are a **proper colouring** of the
vertices of the triangulation `g`: vertices that are glued to each other have the same colour, and
the two ends of an edge have different colours.

See more: standard textbooks -/
structure IsProperColouring (g : TetrahedralGluing τ) (c : τ → Fin 4 → V) : Prop where
  /-- A vertex of a face has the colour of the vertex to which it is glued. -/
  map_eq : ∀ f a, a ≠ f.2 → c (g.partner f).1 (g.vertexMap f a) = c f.1 a
  /-- The ends of an edge of a tetrahedron have different colours. -/
  ne : ∀ t a b, a ≠ b → c t a ≠ c t b

end Published2.VertexColouring
