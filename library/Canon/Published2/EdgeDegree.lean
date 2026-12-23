import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The degree of an edge of a gluing of tetrahedra

A gluing of tetrahedra identifies edges of different tetrahedra, and edges of the same tetrahedron.
The degree of an edge of the glued space is the number of edges of the tetrahedra that become this
edge. The tetrahedra around it form a cycle, in which each one is followed by its neighbour across
the next face.

* `Published2.EdgeDegree.simplex`: the simplices of the space of a gluing.
* `Published2.EdgeDegree.degree`: the degree of such a simplex.
* `Published2.EdgeDegree.Corner`, `Published2.EdgeDegree.next`: the places in the cycles of
  tetrahedra around the edges, and the step from one place to the next.
-/

namespace Published2.EdgeDegree

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- The vertex, edge, triangle or tetrahedron of the space of a gluing that comes from the face of
the tetrahedron `t` with the vertices in `s`: the image of this closed face in the quotient. Faces
that the gluing identifies have the same image.

See more: rst-traversing-three-manifold p.12 -/
def simplex (t : τ) (s : Finset (Fin 4)) : Set g.space :=
  (fun x => Quot.mk g.Glued ⟨t, x⟩) '' {x : stdSimplex ℝ (Fin 4) | ∀ a ∉ s, x a = 0}

/-- The degree of a vertex, edge, triangle or tetrahedron `c` of the space of a gluing: the number
of faces of the tetrahedra, before they are glued, whose image is `c`.

See more: rst-traversing-three-manifold p.12
Convention: there may be infinitely many tetrahedra, and an edge may be glued to itself reversed, which the source excludes; the degree is `0` for a set `c` that is no simplex of the space, and also if infinitely many faces have the image `c`. -/
noncomputable def degree (c : Set g.space) : ℕ :=
  Nat.card {f : τ × Finset (Fin 4) // f.2.Nonempty ∧ simplex g f.1 f.2 = c}

variable (τ) in
/-- A place in a cycle of tetrahedra around an edge: a tetrahedron with two different faces, given
by the vertices opposite to them. The edge is the intersection of the two faces; a walk around it
enters the tetrahedron through the first face and leaves it through the second.

See more: rst-traversing-three-manifold p.11 -/
abbrev Corner : Type u :=
  {x : τ × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2}

/-- One step of the walk around an edge: cross the second face into the neighbouring tetrahedron,
and turn there to the other face that contains the edge.

See more: rst-traversing-three-manifold p.11 -/
def next (x : Corner τ) : Corner τ :=
  ⟨((g.partner (x.1.1, x.1.2.2)).1, g.vertexMap (x.1.1, x.1.2.2) x.1.2.2,
    g.vertexMap (x.1.1, x.1.2.2) x.1.2.1), fun h => x.2 ((Equiv.injective _ h).symm)⟩

end Published2.EdgeDegree
