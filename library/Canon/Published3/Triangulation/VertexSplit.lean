/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# Contracting an edge of glued tetrahedra

An edge of a triangulated 3-manifold with two different ends can be contracted to a point: the
tetrahedra around it are pressed flat, and the faces on their two sides are glued to each other.
Read backwards this splits a vertex into two, joined by a new edge, and opens the tetrahedra at the
vertex along a circle of faces.

## Main definitions

* `Published3.IsEdgeContraction`: the contraction of an edge in a gluing of tetrahedra.
-/

namespace Published3

open Equiv TuraevViro

universe u v

variable {τ : Type u} {σ : Type v}

/-- The gluing `K` arises from the gluing `L` by the **contraction of an edge**.  The tetrahedra
`inr s` of `L` are those around the edge, which joins the vertices `0` and `1` of each of them, two
different vertices of `L`.  They are pressed flat, so that each brings the two faces opposite to the
ends of the edge together; the other tetrahedra are those of `K`, where the ends of the edge are one
vertex.

See more: standard textbooks
Convention: the tetrahedra around the edge may not lie next to each other on the faces opposite to its ends, so that each of these faces is also one of a tetrahedron that stays. -/
structure IsEdgeContraction (L : TetrahedralGluing (τ ⊕ σ)) (K : TetrahedralGluing τ) : Prop where
  /-- There is a tetrahedron around the edge. -/
  nonempty : Nonempty σ
  /-- The tetrahedra around the edge are glued to one another along their faces at it. -/
  glue_around : ∀ s a, a ≠ 0 → a ≠ 1 → (L.partner (.inr s, a)).1.isRight ∧
    L.vertexMap (.inr s, a) 0 = 0 ∧ L.vertexMap (.inr s, a) 1 = 1
  /-- They stand around one edge. -/
  edge_eq : ∀ s s', L.edge (.inr s) 0 1 = L.edge (.inr s') 0 1
  /-- The ends of the edge are different vertices. -/
  vertex_ne : ∀ s, L.vertex (.inr s) 0 ≠ L.vertex (.inr s) 1
  /-- The faces opposite to the ends of the edge are glued to tetrahedra that stay. -/
  glue_outer : ∀ s a, a = 0 ∨ a = 1 → (L.partner (.inr s, a)).1.isLeft
  /-- Two faces of `K` are glued directly as in `L`, or across a tetrahedron pressed flat. -/
  glue_old : ∀ f : τ × Fin 4,
    (L.partner (.inl f.1, f.2) = (.inl (K.partner f).1, (K.partner f).2) ∧
      L.vertexMap (.inl f.1, f.2) = K.vertexMap f) ∨
    ∃ s a, (a = 0 ∨ a = 1) ∧ L.partner (.inl f.1, f.2) = (.inr s, a) ∧
      L.partner (.inr s, swap 0 1 a) = (.inl (K.partner f).1, (K.partner f).2) ∧
      L.vertexMap (.inr s, swap 0 1 a) * swap 0 1 * L.vertexMap (.inl f.1, f.2) = K.vertexMap f
  /-- The ends of the edge become one vertex `v` of `K`. -/
  vertex_eq : ∃ v, ∀ t k s a, a = 0 ∨ a = 1 →
    L.vertex (.inl t) k = L.vertex (.inr s) a → K.vertex t k = v

end Published3
