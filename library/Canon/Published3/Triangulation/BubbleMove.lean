/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# Bubble moves on glued tetrahedra with a link

A link in a triangulated 3-manifold can be carried along as a set of edges of the triangulation.
The bubble move opens the triangulation along a face one of whose edges is in the link, fills the
gap with two tetrahedra around a new vertex, and leads the link through that vertex.  Here it is
made on the combinatorial side, on tetrahedra with their faces glued in pairs, without a map to a
space.

## Main definitions

* `Published3.LinkedGluing`: an H-triangulation, a gluing of tetrahedra with a Hamiltonian link.
* `Published3.LinkedGluing.BubblePlace`: a face with an edge in the link, where the move is made.
* `Published3.LinkedGluing.BubblePlace.result`: the gluing after the move, with the new link.
* `Published3.LinkedGluing.IsBubbleMove`: the move as a relation, up to isomorphism.
-/

namespace Published3

open Equiv TuraevViro

universe u v

/-- An **H-triangulation**: tetrahedra with their faces glued in pairs, and a set of edges of this
gluing, the edges of the **link**.  The triangulation is quasi-regular, so the vertices of each
tetrahedron are different, and the link is Hamiltonian: every vertex is an end of exactly two of its
edges.

See more: gpt-modified-6j-symbols p.25
Convention: the triangulation is given by its gluing alone; in the source the tetrahedra form a closed orientable 3-manifold, which is not asked here. -/
structure LinkedGluing (τ : Type u) extends TetrahedralGluing τ where
  /-- The edges of the link. -/
  link : Set toTetrahedralGluing.Edge
  /-- The vertices of a tetrahedron are different. -/
  vertex_injective : ∀ t, Function.Injective (toTetrahedralGluing.vertex t)
  /-- Every vertex is an end of two edges of the link. -/
  ncard_link : ∀ t a, {e ∈ link | ∃ s k l h, toTetrahedralGluing.edge s k l h = e ∧
    toTetrahedralGluing.vertex s k = toTetrahedralGluing.vertex t a}.ncard = 2

namespace LinkedGluing

variable {τ : Type u} {σ : Type v}

/-- Tetrahedra with their faces glued in pairs, together with any set of edges of this gluing. -/
abbrev Data (τ : Type u) : Type u :=
  Σ g : TetrahedralGluing τ, Set g.Edge

/-- The gluing of an H-triangulation with the edges of its link. -/
abbrev data (K : LinkedGluing τ) : Data τ :=
  ⟨K.toTetrahedralGluing, K.link⟩

/-- Two gluings with sets of edges are isomorphic: a bijection of the tetrahedra and a renumbering
of the vertices of each carry the pairs of faces, their gluing and the edges of the set from the one
to the other. -/
def Data.IsIso (K : Data τ) (L : Data σ) : Prop :=
  ∃ (e : τ ≃ σ) (π : τ → Perm (Fin 4)),
    (∀ f : τ × Fin 4,
      L.1.partner (e f.1, π f.1 f.2) =
          (e (K.1.partner f).1, π (K.1.partner f).1 (K.1.partner f).2) ∧
        L.1.vertexMap (e f.1, π f.1 f.2) = π (K.1.partner f).1 * K.1.vertexMap f * (π f.1)⁻¹) ∧
    ∀ t k l (h : k ≠ l),
      L.1.edge (e t) (π t k) (π t l) ((π t).injective.ne h) ∈ L.2 ↔ K.1.edge t k l h ∈ K.2

/-- A **place for a bubble move**: a face `v₁v₂v₃` with its edge `v₂v₃` in the link.  It is given by
one of the two tetrahedra at the face and a numbering of the vertices of this tetrahedron:
`names 0`, `names 1`, `names 2` are `v₁`, `v₂`, `v₃`, and `names 3` is the vertex off the face.

See more: gpt-modified-6j-symbols p.28
Convention: the numbering need not respect an orientation; the gluing and the set of edges are any ones, in the source they form an H-triangulation of a manifold with a link. -/
structure BubblePlace (K : Data τ) where
  /-- A tetrahedron at the face. -/
  tet : τ
  /-- The numbering of its vertices. -/
  names : Perm (Fin 4)
  /-- The edge `v₂v₃` is in the link. -/
  mem_link : K.1.edge tet (names 1) (names 2) (names.injective.ne (by decide)) ∈ K.2

namespace BubblePlace

variable {K : Data τ} (P : BubblePlace K)

/-- The face at which the move is made, as a side of the chosen tetrahedron. -/
def face : τ × Fin 4 :=
  (P.tet, P.names 3)

/-- The edge `v₂v₃`, which leaves the link. -/
def oldEdge : K.1.Edge :=
  K.1.edge P.tet (P.names 1) (P.names 2) (P.names.injective.ne (by decide))

variable [DecidableEq τ]

/-- The gluing after the move: the two tetrahedra that met along the face are unglued there, and
two new tetrahedra are put between them.  Each of these has the vertices `0`, `1`, `2` at `v₁`,
`v₂`, `v₃` and the vertex `3` at the new vertex, and they are glued to each other along their three
faces there. -/
def gluing : TetrahedralGluing (τ ⊕ Fin 2) where
  partner
    | (.inl t, a) =>
      if (t, a) = P.face then (.inr 0, 3)
      else if (t, a) = K.1.partner P.face then (.inr 1, 3)
      else (.inl (K.1.partner (t, a)).1, (K.1.partner (t, a)).2)
    | (.inr i, a) =>
      if a ≠ 3 then (.inr (1 - i), a)
      else if i = 0 then (.inl P.face.1, P.face.2)
      else (.inl (K.1.partner P.face).1, (K.1.partner P.face).2)
  vertexMap
    | (.inl t, a) =>
      if (t, a) = P.face then P.names⁻¹
      else if (t, a) = K.1.partner P.face then P.names⁻¹ * K.1.vertexMap (t, a)
      else K.1.vertexMap (t, a)
    | (.inr i, a) =>
      if a ≠ 3 then 1
      else if i = 0 then P.names
      else K.1.vertexMap P.face * P.names
  partner_partner := by
    have hne := K.1.partner_ne P.face
    rintro ⟨t | i, a⟩
    · by_cases h : (t, a) = P.face
      · simp [if_pos h, ← (Prod.ext_iff.1 h).1, ← (Prod.ext_iff.1 h).2]
      · by_cases h' : (t, a) = K.1.partner P.face
        · simp [if_neg h, if_pos h', ← (Prod.ext_iff.1 h').1, ← (Prod.ext_iff.1 h').2]
        · have h1 : K.1.partner (t, a) ≠ P.face := fun e => h' (by rw [← e, K.1.partner_partner])
          have h2 : K.1.partner (t, a) ≠ K.1.partner P.face := fun e =>
            h (by rw [← K.1.partner_partner (t, a), e, K.1.partner_partner])
          simp [h, h', h1, h2, K.1.partner_partner]
    · by_cases ha : a = 3
      · subst ha
        fin_cases i <;> simp [hne]
      · simp [ha]
  partner_ne := by
    rintro ⟨t | i, a⟩
    · have := K.1.partner_ne (t, a)
      dsimp only
      split_ifs <;> simp_all [Prod.ext_iff]
    · by_cases ha : a = 3
      · subst ha
        fin_cases i <;> simp
      · fin_cases i <;> simp [ha]
  vertexMap_self := by
    rintro ⟨t | i, a⟩
    · have := K.1.vertexMap_self (t, a)
      by_cases h : (t, a) = P.face
      · simp only [if_pos h]
        simp [show a = P.names 3 from congrArg Prod.snd h]
      · by_cases h' : (t, a) = K.1.partner P.face
        · simp only [if_neg h, if_pos h', Perm.mul_apply, this]
          rw [h', K.1.partner_partner]
          simp [face]
        · simpa [h, h'] using this
    · by_cases ha : a = 3
      · subst ha
        have := K.1.vertexMap_self P.face
        fin_cases i <;> simp_all [face]
      · simp [ha]
  vertexMap_partner := by
    have hne := K.1.partner_ne P.face
    rintro ⟨t | i, a⟩
    · by_cases h : (t, a) = P.face
      · simp [h]
      · by_cases h' : (t, a) = K.1.partner P.face
        · simp only [if_neg h, if_pos h']
          rw [h', K.1.vertexMap_partner]
          simp
        · have h1 : K.1.partner (t, a) ≠ P.face := fun e => h' (by rw [← e, K.1.partner_partner])
          have h2 : K.1.partner (t, a) ≠ K.1.partner P.face := fun e =>
            h (by rw [← K.1.partner_partner (t, a), e, K.1.partner_partner])
          simp [h, h', h1, h2, K.1.vertexMap_partner]
    · by_cases ha : a = 3
      · subst ha
        fin_cases i <;> simp [hne, K.1.vertexMap_partner]
      · simp [ha]

/-- The triangulation after a **bubble move**: the tetrahedra that meet along the face `v₁v₂v₃` are
unglued there, and a ball made of two tetrahedra around a new vertex `v` is inserted between the two
copies of the face.  In the link the edge `v₂v₃` is replaced by the two edges `vv₂` and `vv₃`; its
other edges stay.

See more: gpt-modified-6j-symbols p.28
See more: rst-traversing-three-manifold p.19
Convention: the two new tetrahedra have the vertices `0`, `1`, `2` at `v₁`, `v₂`, `v₃` and `3` at `v`, so they are mirror images of each other; the old ones keep their numberings. An H-triangulation becomes an H-triangulation. -/
def result : Data (τ ⊕ Fin 2) :=
  ⟨P.gluing, {e | (∃ t k l h, K.1.edge t k l h ∈ K.2 ∧ K.1.edge t k l h ≠ P.oldEdge ∧
      P.gluing.edge (.inl t) k l h = e) ∨
    e = P.gluing.edge (.inr 0) 3 1 ∨ e = P.gluing.edge (.inr 0) 3 2}⟩

end BubblePlace

open Classical in
/-- The bubble moves of gluings with any sets of edges. -/
def Data.IsBubbleMove (K : Data τ) (L : Data σ) : Prop :=
  ∃ P : BubblePlace K, P.result.IsIso L

/-- The H-triangulation `L` arises from `K` by a (positive) **bubble move**: up to isomorphism it is
the result of the move at some place of `K`.

See more: gpt-modified-6j-symbols p.28
Convention: the negative bubble move from `L` to `K` is the same relation read backwards. -/
def IsBubbleMove (K : LinkedGluing τ) (L : LinkedGluing σ) : Prop :=
  K.data.IsBubbleMove L.data

end LinkedGluing

end Published3
