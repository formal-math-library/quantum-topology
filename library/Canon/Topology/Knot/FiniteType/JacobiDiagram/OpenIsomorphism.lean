import Canon.Topology.Knot.FiniteType.JacobiDiagram.Space

/-!
# Isomorphisms of open Jacobi diagrams

An open Jacobi diagram is a `JacobiDiagram (.twist 0) Y`, a uni-trivalent graph without skeleton:
its half-edges are the slots `HalfEdge.inner v k`, for `k : Fin 3`, of the trivalent vertices `v`,
in their cyclic order, and the legs `HalfEdge.leg y n`, the half-edges at the univalent vertices,
which carry a colour `y : Y`; the involution `pair` joins the half-edges into edges.

`JacobiDiagram.OpenIsomorphism D D'` is the type of the isomorphisms from `D` to `D'`.
-/

namespace JacobiDiagram

variable {Y : Type*}

/-- An isomorphism from the open Jacobi diagram `D` to `D'`: a bijection between the half-edges
of `D` and those of `D'`, with a bijection between the trivalent vertices, that respects
incidence and the cyclic orders. Two half-edges forming one edge go to two half-edges forming one
edge; the three half-edges at a trivalent vertex `v` go to the three half-edges at the image
of `v`, in the same cyclic order; and the half-edge at a univalent vertex goes to the half-edge at
a univalent vertex of the same colour. The diagrams are isomorphic when
`Nonempty (OpenIsomorphism D D')`.

See more: cdm-vassiliev-book p.142
Convention: `.twist 0` is the skeleton with no component, so a diagram has no `foot`. Univalent vertices carry colours in `Y`, kept by an isomorphism; the source has one colour, `Y = Unit`. A univalent vertex is given by its half-edge: the bijection between them is the one between the legs. -/
structure OpenIsomorphism (D D' : JacobiDiagram (.twist 0) Y) where
  /-- The bijection between the half-edges. -/
  toEquiv : D.ends ≃ D'.ends
  /-- The bijection between the trivalent vertices. -/
  vertexEquiv : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends} ≃ {v : ℕ // HalfEdge.inner v 0 ∈ D'.ends}
  /-- Two half-edges forming one edge go to two half-edges forming one edge. -/
  map_pair : ∀ e e' : D.ends, D.pair e = e' → D'.pair (toEquiv e) = toEquiv e'
  /-- The half-edges at a trivalent vertex `v` go to the half-edges at the image of `v`, and the
  cyclic order is kept: for one rotation `r`, the slot `k` goes to the slot `k + r`. -/
  map_inner : ∀ v : {v : ℕ // HalfEdge.inner v 0 ∈ D.ends}, ∃ r : Fin 3,
    ∀ (k : Fin 3) (e : D.ends), (e : HalfEdge (.twist 0) Y) = .inner v k →
      (toEquiv e : HalfEdge (.twist 0) Y) = .inner (vertexEquiv v) (k + r)
  /-- The half-edge at a univalent vertex goes to the half-edge at a univalent vertex of the same
  colour. -/
  map_leg : ∀ (e : D.ends) (y : Y) (n : ℕ), (e : HalfEdge (.twist 0) Y) = .leg y n →
    ∃ m, (toEquiv e : HalfEdge (.twist 0) Y) = .leg y m

end JacobiDiagram
