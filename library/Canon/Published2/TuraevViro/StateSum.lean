/-
State sums of Turaev–Viro type with given weights.
-/
import Canon.Published2.Triangulation.TruncatedGluing
import Canon.Topology.ThreeManifold.TuraevViro.Basic

/-!
# State sums of Turaev–Viro type

A state sum colours the edges of a triangulated 3-manifold and adds up products of local weights: a
weight for each edge, which depends on its colour, a weight for each triangle, which depends on the
colours of its three edges, and a symbol for each tetrahedron, which depends on the colours of its
six edges. The Turaev–Viro invariants are the case in which the weights are built from the quantum
`6j`-symbols.

## Main definitions

* `Published2.TuraevViro.Weights C R`: the weights of a state sum with colours in `C` and values in
  `R`.
* `Published2.TuraevViro.triangleWeight`, `Published2.TuraevViro.tetrahedronWeight`: the weights of
  a triangle and of a tetrahedron of a coloured triangulation.
* `Published2.TuraevViro.colouringWeight`: the weight of a colouring.
* `Published2.TuraevViro.stateSum`: the state sum.
-/

noncomputable section

open TuraevViro

namespace Published2.TuraevViro

/-- The **weights of a state sum** of Turaev–Viro type, with colours in `C` and values in `R`: a
weight `|i|` of a colour, a weight `|i, j, k|` of the colours of the edges of a triangle, which does
not depend on their order, a symbol `|i j k; l m n|` of the colours of the edges of a tetrahedron,
and a factor for each vertex. In the symbol `i, j, k` are the colours of the edges of a triangle and
`l, m, n` those of the opposite edges; it has the symmetries of the tetrahedron.

See more: Detcherry, Kalfagianni and Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
arXiv:1701.07818, Definition 2.7 (after Turaev and Viro, 1992)
See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: any weights with these symmetries, the quantum ones being the source's case; the factor for a vertex is the square of the source's `η`; a colouring that is not admissible is given the weight zero by one of its triangles, which have no weights of their own in the paper of Turaev and Viro. -/
structure Weights (C R : Type*) where
  /-- The weight of an edge. -/
  edge : C → R
  /-- The weight of a triangle. -/
  triangle : C → C → C → R
  /-- The symbol of a tetrahedron. -/
  tetrahedron : C → C → C → C → C → C → R
  /-- The factor for a vertex. -/
  vertex : R
  triangle_swap_left : ∀ i j k, triangle i j k = triangle j i k
  triangle_swap_right : ∀ i j k, triangle i j k = triangle i k j
  tetrahedron_swap_left : ∀ i j k l m n, tetrahedron i j k l m n = tetrahedron j i k m l n
  tetrahedron_swap_right : ∀ i j k l m n, tetrahedron i j k l m n = tetrahedron i k j l n m
  tetrahedron_flip : ∀ i j k l m n, tetrahedron i j k l m n = tetrahedron i m n l j k

variable {τ C R : Type*} {g : TetrahedralGluing τ}

/-- The **weight of a triangle** of a coloured triangulation: the weight of the colours of its three
edges, for the triangle of the tetrahedron `t` opposite the vertex `a`.

See more: detcherry-kalfagianni-yang-tv-volume p.22 -/
def triangleWeight (w : Weights C R) (c : g.Edge → C) (t : τ) (a : Fin 4) : R :=
  w.triangle (c (Quot.mk _ (t, faceEdge a 0 1))) (c (Quot.mk _ (t, faceEdge a 1 2)))
    (c (Quot.mk _ (t, faceEdge a 0 2)))

/-- The **weight of a tetrahedron** of a coloured triangulation: the symbol of the colours of its
six edges, which join the vertices `0` and `1`, `0` and `2`, `1` and `2`, and opposite to them `2`
and `3`, `1` and `3`, `0` and `3`.

See more: Detcherry, Kalfagianni and Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
arXiv:1701.07818, Definition 2.7 (after Turaev and Viro, 1992)
See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the vertices `1, 2, 3, 4` of the usual numbering are `0, 1, 2, 3` here. -/
def tetrahedronWeight (w : Weights C R) (c : g.Edge → C) (t : τ) : R :=
  w.tetrahedron (c (g.edge t 0 1)) (c (g.edge t 0 2)) (c (g.edge t 1 2)) (c (g.edge t 2 3))
    (c (g.edge t 1 3)) (c (g.edge t 0 3))

variable [CommRing R]

/-- The **weight of a colouring** of the edges of a triangulation: the product of the weights of all
edges, triangles and tetrahedra.

See more: Detcherry, Kalfagianni and Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
arXiv:1701.07818, Definition 2.7 (after Turaev and Viro, 1992)
See more: detcherry-kalfagianni-yang-tv-volume p.22
Convention: the triangulation has finitely many tetrahedra; the weight of a triangle is read in either of the two tetrahedra that contain it. -/
def colouringWeight (w : Weights C R) (c : g.Edge → C) : R :=
  (∏ᶠ e, w.edge (c e)) * (∏ᶠ f : g.Face, triangleWeight w c f.out.1 f.out.2) *
    ∏ᶠ t, tetrahedronWeight w c t

/-- The **state sum** of Turaev–Viro type of a triangulation `G`, some vertices of which may be
ideal: the sum of the weights of all colourings of the edges, times the factor for a vertex for each
vertex that is not ideal.

See more: Detcherry, Kalfagianni and Yang, Turaev-Viro invariants, colored Jones polynomials and volume,
arXiv:1701.07818, Definition 2.7 (after Turaev and Viro, 1992)
See more: detcherry-kalfagianni-yang-tv-volume p.22 ; detcherry-kalfagianni-gromov-norm p.8
Convention: finitely many colours; a function of the triangulation, which for the quantum weights is an invariant of the manifold. -/
def stateSum (w : Weights C R) (G : TruncatedTetrahedralGluing) : R :=
  w.vertex ^ Nat.card {v : G.toTetrahedralGluing.space //
      (∃ t a, G.toTetrahedralGluing.vertex t a = v) ∧ ¬ Triangulation.IsIdealVertex G v} *
    ∑ᶠ c : G.toTetrahedralGluing.Edge → C, colouringWeight w c

end Published2.TuraevViro
