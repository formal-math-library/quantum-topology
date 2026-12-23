/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.CombinatorialMap.Basic
import Canon.Topology.PiecewiseLinear.Pachner

/-!
# The link of a vertex of glued tetrahedra

A small triangle cut off at each corner of a tetrahedron that lies at a vertex: together these
triangles form a closed surface, the link of the vertex. Its triangles, edges and vertices stand for
the tetrahedra, the faces and the edges at the vertex. On an oriented gluing the link is an oriented
surface, given here by its combinatorial map.

## Main definitions

* `Published3.IsVertexLink`: a combinatorial map is the link of a vertex.
-/

namespace Published3

open Equiv

universe u

variable {τ : Type u} {D V E F : Type*} [Finite D]

/-- The combinatorial map `M` is the **link of the vertex** `v` in the gluing `K` of positively
numbered tetrahedra. A dart of `M` stands for a tetrahedron `t` with a positive order
`π 0, π 1, π 2, π 3` of its vertices that begins at `v`. In the triangle cut off at `v` it runs
along the side on the face opposite to `π 3`, from the edge `π 0 π 1` to the edge `π 0 π 2`; the
next side of the triangle runs on to the edge `π 0 π 3`, and the reverse of the dart lies in the
tetrahedron on the other side of the face. The surface itself, made of the triangles as a subset of
the glued space, is `TetrahedralGluing.IsVertexLink`.

See more: rst-traversing-three-manifold p.11
Convention: even permutations are the positive orders, and the link is oriented as the boundary of a ball around `v`; such an `M` exists only if the faces at `v` are glued by odd permutations, as in an oriented gluing. -/
def IsVertexLink (K : TetrahedralGluing τ) (v : K.space) (M : CombinatorialMapB D V E F) : Prop :=
  (∃ t a, K.vertex t a = v) ∧
    ∃ e : D ≃ {x : τ × Perm (Fin 4) // Perm.sign x.2 = 1 ∧ K.vertex x.1 (x.2 0) = v},
      ∀ d, (e ((M.rot⁻¹ * M.flip) d)).1 = ((e d).1.1, (e d).1.2 * swap 1 2 * swap 2 3) ∧
        (e (M.flip d)).1 = ((K.partner ((e d).1.1, (e d).1.2 3)).1,
          K.vertexMap ((e d).1.1, (e d).1.2 3) * (e d).1.2 * swap 1 2)

end Published3
