/-
Gluing data for the quotient of an invariant triangulation.
-/
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The quotient of an invariant triangulation

Let a group act on a triangulated 3-manifold so that it permutes the tetrahedra and preserves no
tetrahedron, except by the neutral element. The quotient is again made of tetrahedra, one for each
orbit. To describe it, one chooses a tetrahedron in each orbit. Each of its faces is also a face of
a translate of one of the chosen tetrahedra, and the group element of this translate pairs the two
faces.

## Main definition

* `Published3.OrbitGluing Γ 𝒯 ι`: representatives of the orbits of tetrahedra with the pairings of
  their faces.
-/

namespace Published3

/-- **Gluing data for the quotient of an invariant triangulation** by the group `Γ`. The tetrahedra
have their vertices in a set `V`, on which `Γ` acts, and `𝒯` is the set of all of them, each given
as the set of its four vertices. The data consist of

* representatives of the orbits, with their vertices numbered: every tetrahedron is a translate of
  exactly one of them, by exactly one element of `Γ`;
* the pairing of the faces of the representatives, with the element of `Γ` for each face. Let the
  face `(i, a)`, which lies opposite to the vertex `a` of the representative `i`, be paired with a
  face of the representative `j`. The translate of `j` by `element (i, a)` is the tetrahedron on the
  other side of this face, and its vertex with the number `vertexMap (i, a) c` is the vertex `c` of
  `i`.

The numberings are coherently oriented, so the maps of the vertex numbers, which send the vertex
opposite to a face to the one opposite to its partner, are odd permutations.

See more: neumann-yang-bloch-invariants-hyperbolic p.10
See more: purcell-hyperbolic-knot-theory p.96
Convention: tetrahedra are determined by their vertices, as ideal tetrahedra of hyperbolic space are by their ideal vertices; any group acting on a set of vertices is allowed, where the sources have a Kleinian group. -/
structure OrbitGluing (Γ : Type*) [Group Γ] {V : Type*} [MulAction Γ V] (𝒯 : Set (Set V)) (ι : Type*)
    extends TetrahedralGluing ι where
  /-- The numbered vertices of the representatives. -/
  vertex : ι → Fin 4 ↪ V
  /-- The translates of the representatives are tetrahedra. -/
  range_mem : ∀ (γ : Γ) i, Set.range (fun a => γ • vertex i a) ∈ 𝒯
  /-- Every tetrahedron is a translate of one representative, by one element. -/
  existsUnique_range_eq : ∀ t ∈ 𝒯, ∃! p : Γ × ι, Set.range (fun a => p.1 • vertex p.2 a) = t
  /-- The group element that carries the partner of a face to it. -/
  element : ι × Fin 4 → Γ
  /-- The partner is carried back by the inverse element. -/
  element_partner : ∀ f, element (partner f) = (element f)⁻¹
  /-- The vertices of the face are those of its partner, moved by the element. -/
  element_smul : ∀ f c, c ≠ f.2 → element f • vertex (partner f).1 (vertexMap f c) = vertex f.1 c
  /-- The translate lies on the other side of the face. -/
  element_smul_ne : ∀ f, element f • vertex (partner f).1 (partner f).2 ≠ vertex f.1 f.2
  /-- The numberings are coherently oriented. -/
  sign_vertexMap : ∀ f, Equiv.Perm.sign (vertexMap f) = -1

end Published3
