import Canon.Topology.PiecewiseLinear.Pachner

/-!
# Oriented edges of a gluing of tetrahedra

Gluing the faces of tetrahedra in pairs identifies edges of the tetrahedra, and it matches up the
ends of the edges that it identifies. So an orientation of an edge of a tetrahedron orients the
edge of the glued space, unless that edge is folded onto itself: a chain of face pairings may
carry an edge of a tetrahedron back to itself with its two ends exchanged.

## Main definitions

* `Published2.OrientedEdge.Glued`: the identifications of ordered pairs of vertices that the face
  pairings make.
* `Published2.OrientedEdge`: the oriented edges of the glued space.
* `Published2.OrientedEdge.of`: the oriented edge that an edge of a tetrahedron forms.
* `Published2.OrientedEdge.reverse`: an edge with the opposite orientation.
* `Published2.OrientedEdge.NoneReversed`: no edge is glued to itself with its ends exchanged.
-/

namespace Published2

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- One identification of ordered pairs of vertices. The pair `(t, b, c)` consists of the vertices
`b` and `c` of the tetrahedron `t`, in this order; it is carried to the pair `(t', b', c')` when
both vertices lie in one face of `t` and the pairing of this face with a face of `t'` takes `b` to
`b'` and `c` to `c'`. For `b ≠ c` this is an identification of oriented edges of tetrahedra, from
`b` to `c` and from `b'` to `c'`, and for `b = c` one of vertices.

See more: rst-traversing-three-manifold p.11 -/
def OrientedEdge.Glued (x y : τ × Fin 4 × Fin 4) : Prop :=
  ∃ a, a ≠ x.2.1 ∧ a ≠ x.2.2 ∧ (g.partner (x.1, a)).1 = y.1 ∧
    g.vertexMap (x.1, a) x.2.1 = y.2.1 ∧ g.vertexMap (x.1, a) x.2.2 = y.2.2

/-- The oriented edges of the space of a gluing: an oriented edge is a class of oriented edges of
the tetrahedra, given by a tetrahedron with two different vertices of it, under the identifications
that the face pairings make.

See more: borot-eynard-all-order-asymptotics p.10
Convention: for any gluing; when an edge is glued to itself with its ends exchanged, which does not happen in a manifold, its two orientations are the same oriented edge. -/
def OrientedEdge : Type u :=
  Quot fun x y : {x : τ × Fin 4 × Fin 4 // x.2.1 ≠ x.2.2} => OrientedEdge.Glued g x y

namespace OrientedEdge

/-- The oriented edge of the glued space that is formed by the edge of the tetrahedron `t` pointing
from its vertex `b` to its vertex `c`.

See more: borot-eynard-all-order-asymptotics p.10 -/
def of (t : τ) {b c : Fin 4} (h : b ≠ c) : OrientedEdge g :=
  Quot.mk _ ⟨(t, b, c), h⟩

variable {g} in
/-- The same edge with the opposite orientation.

See more: gpt-modified-6j-symbols p.26 -/
def reverse : OrientedEdge g → OrientedEdge g :=
  Quot.map (fun x => ⟨(x.1.1, x.1.2.2, x.1.2.1), x.2.symm⟩)
    fun _ _ ⟨a, hb, hc, ht, hb', hc'⟩ => ⟨a, hc, hb, ht, hc', hb'⟩

/-- No edge of the glued space is identified with itself in the opposite orientation.

See more: rst-traversing-three-manifold p.11 -/
def NoneReversed : Prop :=
  ∀ e : OrientedEdge g, e.reverse ≠ e

end OrientedEdge

end Published2
