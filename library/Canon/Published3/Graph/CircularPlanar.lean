/-
Circular planar graphs: graphs drawn in a disc with some vertices on its boundary circle.
-/
import Canon.Graph.Planar
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Circular planar graphs

A circular planar graph is a graph drawn without crossings in a closed disc, such that some of its
vertices lie on the boundary circle in a given cyclic order. In the plane these vertices lie on the
outer face. Outside the disc there is then room for one more vertex that is joined to all of them,
and the edges leave it in the given cyclic order. This describes the drawing by a rotation system.

## Main definitions

* `Published3.addApex G v`: the graph `G` with a new vertex joined to the vertices `v i`.
* `Published3.IsCircularPlanar G v`: the graph `G` is circular planar with boundary `v`.
-/

namespace Published3

open scoped Graph

variable {α β : Type*} {n : ℕ}

/-- The multigraph `G` with a new vertex `none` and, for each `i`, a new edge between the new vertex
and the vertex `v i`. -/
def addApex (G : Graph α β) (v : Fin n → α) : Graph (Option α) (β ⊕ Fin n) where
  vertexSet := insert none (some '' (V(G) ∪ Set.range v))
  edgeSet := Sum.inl '' E(G) ∪ Set.range Sum.inr
  IsLink
    | .inl e, p, q => ∃ x y, G.IsLink e x y ∧ p = some x ∧ q = some y
    | .inr i, p, q => s(p, q) = s(none, some (v i))
  isLink_symm
    | .inl _, _ => ⟨fun _ _ ⟨x, y, h, hx, hy⟩ => ⟨y, x, h.symm, hy, hx⟩⟩
    | .inr _, _ => ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro (e | i) p q p' q' h h'
    · obtain ⟨x, y, h, rfl, rfl⟩ := h
      obtain ⟨x', y', h', rfl, rfl⟩ := h'
      exact (h.left_eq_or_eq h').imp (congrArg some) (congrArg some)
    · rcases Sym2.eq_iff.1 (h.trans h'.symm) with h | h
      exacts [.inl h.1, .inr h.1]
  edge_mem_iff_exists_isLink := by
    rintro (e | i)
    · simp [Graph.edge_mem_iff_exists_isLink]
    · exact ⟨fun _ => ⟨none, some (v i), rfl⟩, fun _ => .inr ⟨i, rfl⟩⟩
  left_mem_of_isLink := by
    rintro (e | i) p q h
    · obtain ⟨x, y, h, rfl, -⟩ := h
      exact .inr ⟨x, .inl h.left_mem, rfl⟩
    · rcases Sym2.eq_iff.1 h with h | h
      exacts [.inl h.1, .inr ⟨v i, .inr ⟨i, rfl⟩, h.1.symm⟩]

/-- The finite multigraph `G` is a **circular planar graph** with the boundary vertices `v 0`, …,
`v (n - 1)`: these are different vertices of `G`, and `G` has a drawing without crossings in a
closed disc in which they lie on the boundary circle, in this cyclic order. Equivalently `G` has a
drawing in the plane with these vertices on the outer face in this cyclic order.

The drawing is recorded by the rotation system of a drawing in the sphere of `G` with one more
vertex outside the disc, joined to the boundary vertices by edges that leave it in the given order.

See more: standard notion (E. B. Curtis, D. Ingerman and J. A. Morrow, Circular planar graphs and resistor networks, 1998)
Convention: the graph may have loops, parallel edges and several components, and `n = 0` is allowed; a drawing and its mirror image count alike, so the cyclic order may be read either way. -/
def IsCircularPlanar (G : Graph α β) (v : Fin n → α) : Prop :=
  Function.Injective v ∧ (∀ i, v i ∈ V(G)) ∧ V(G).Finite ∧ E(G).Finite ∧
    ∃ (base : ↥E(addApex G v) × Bool → Option α) (σ : Equiv.Perm (↥E(addApex G v) × Bool)),
      (addApex G v).IsRotationSystem base σ ∧
        (∀ i, base (⟨.inr i, .inr ⟨i, rfl⟩⟩, false) = none ∧
          σ (⟨.inr i, .inr ⟨i, rfl⟩⟩, false) =
            (⟨.inr (finRotate n i), .inr ⟨finRotate n i, rfl⟩⟩, false)) ∧
        (addApex G v).numDartOrbits {σ} +
            (addApex G v).numDartOrbits {σ * (addApex G v).dartFlip} =
          E(addApex G v).ncard + 2 * (addApex G v).numDartOrbits {σ, (addApex G v).dartFlip}

end Published3
