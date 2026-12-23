/-
Incidence numbers and turning numbers before and after a 0–2 move.
-/
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Int.Notation

/-!
# The numbers of a 0–2 move

The gluing equations and the 3D index of an ideal triangulation are read off from its incidence
numbers, which say how often each edge of the triangulation occurs among the two edges of one type
of a tetrahedron, and from the turning numbers of a peripheral curve. A 0–2 move splits one edge
into two halves and puts in two tetrahedra around a new edge. This file states what the move does to
these numbers.

## Main definition

* `Published3.ZeroTwoData G ω G' ω'`: the numbers `G'` and `ω'` are those after a 0–2 move.
-/

namespace Published3

/-- The incidence numbers `G` and the turning numbers `ω` are those of an ideal triangulation with
the edges `E` and the tetrahedra `J`. Here `G e t i` is the number of edges of the type `i` of the
tetrahedron `t` that belong to `e`, and the three types of each tetrahedron are in the cyclic order
of its orientation. Then `G'` and `ω'` are the numbers after a **0–2 move**, which splits one edge
into two halves and adds two tetrahedra around a new edge, for a peripheral curve that goes straight
through the new triangles:

* in the old tetrahedra the numbers of the two halves add up to those of the split edge, the new
  edge does not occur, and all other numbers are kept;
* in a new tetrahedron the new edge is opposite to one of the halves, and the type `newType` of
  these two has no other edges and the turning number zero;
* the two other types have the same numbers in both new tetrahedra, in the opposite order.

See more: ghrs-1-efficient-triangulations p.30
See more: ghrs-1-efficient-triangulations p.31
Convention: the source numbers the types of the new tetrahedra so that the new edge has the first type; here it may have any. -/
structure ZeroTwoData {E J E' J' : Type*} (G : E → J → Fin 3 → ℤ) (ω : J → Fin 3 → ℤ)
    (G' : E' → J' → Fin 3 → ℤ) (ω' : J' → Fin 3 → ℤ) where
  /-- The edge that is split. -/
  splitEdge : E
  /-- The edges after the move: the new edge, the other old edges, and the two halves. -/
  edge : Option ({e // e ≠ splitEdge} ⊕ Fin 2) ≃ E'
  /-- The tetrahedra after the move: the old ones and the two new ones. -/
  tet : J ⊕ Fin 2 ≃ J'
  /-- The type of the new edge in the two new tetrahedra. -/
  newType : Fin 2 → Fin 3
  old_edge : ∀ e t, G' (edge (some (.inl e))) (tet (.inl t)) = G e t
  old_halves : ∀ t, G' (edge (some (.inr 0))) (tet (.inl t)) +
    G' (edge (some (.inr 1))) (tet (.inl t)) = G splitEdge t
  old_newEdge : ∀ t, G' (edge none) (tet (.inl t)) = 0
  new_newEdge : ∀ k, G' (edge none) (tet (.inr k)) = Pi.single (newType k) 1
  new_half : ∀ k l, G' (edge (some (.inr l))) (tet (.inr k)) (newType k) = if l = k then 1 else 0
  new_other : ∀ k e, G' (edge (some (.inl e))) (tet (.inr k)) (newType k) = 0
  new_exchange : ∀ k x, G' (edge (some x)) (tet (.inr k)) (newType k + 1) =
    G' (edge (some x)) (tet (.inr (k + 1))) (newType (k + 1) + 2)
  turning_old : ∀ t, ω' (tet (.inl t)) = ω t
  turning_newType : ∀ k, ω' (tet (.inr k)) (newType k) = 0
  turning_exchange : ∀ k, ω' (tet (.inr k)) (newType k + 1) =
    ω' (tet (.inr (k + 1))) (newType (k + 1) + 2)

end Published3
