import Canon.Published2.JacobiDiagram.DisjointUnion
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra

/-!
# Tests for the disjoint union of uni-trivalent graphs

The edges of a disjoint union, its components, its class in the algebra of coloured diagrams, and
the empty diagram as the neutral element.
-/

namespace Published2.JacobiDiagram.DisjointUnionSanity

open Jacobi

variable {V W U L M N : Type*}

/-- The only uni-trivalent graph without vertices and without legs is the empty diagram. -/
theorem eq_empty (D : Diagram Empty Empty) : D = empty :=
  Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim; exact l.elim]

/-- An edge of the first graph that joins two trivalent vertices. -/
theorem pair_left_vertex (D : Diagram V L) (E : Diagram W M) {v v' : V} {i i' : Fin 3}
    (h : D.pair (Sum.inl (v, i)) = Sum.inl (v', i')) :
    (disjointUnion D E).pair (Sum.inl (Sum.inl v, i)) = Sum.inl (Sum.inl v', i') := by
  have := Diagram.sum_pair_inl D E (Sum.inl (v, i))
  rw [h] at this
  exact this

/-- An edge of the first graph that joins a trivalent vertex to a leg. -/
theorem pair_left_leg (D : Diagram V L) (E : Diagram W M) {v : V} {i : Fin 3} {l : L}
    (h : D.pair (Sum.inl (v, i)) = Sum.inr l) :
    (disjointUnion D E).pair (Sum.inl (Sum.inl v, i)) = Sum.inr (Sum.inl l) := by
  have := Diagram.sum_pair_inl D E (Sum.inl (v, i))
  rw [h] at this
  exact this

/-- The half-edges of the second graph are joined as in the second graph. -/
theorem pair_right (D : Diagram V L) (E : Diagram W M) (y : HalfEdge W M) :
    (disjointUnion D E).pair (Diagram.sumEquiv V W L M (Sum.inr y)) =
      Diagram.sumEquiv V W L M (Sum.inr (E.pair y)) :=
  Diagram.sum_pair_inr D E y

/-- In the disjoint union of two tripods the legs of the second follow each other in the cyclic
order at its vertex. -/
theorem pair_two_tripods : ∀ i : Fin 3,
    (disjointUnion Diagram.tripod Diagram.tripod).pair (Sum.inl (Sum.inr 0, i)) =
      Sum.inr (Sum.inr i) := by
  decide

/-- The points of the two graphs are different points of the disjoint union. -/
theorem map_inr_ne_map_inl (a : V ⊕ L) (b : W ⊕ M) :
    Sum.map Sum.inr Sum.inr b ≠ (Sum.map Sum.inl Sum.inl a : (V ⊕ W) ⊕ (L ⊕ M)) := by
  rcases a with v | l <;> rcases b with w | m <;> simp

/-- No path leads from the first graph to the second. -/
theorem not_linked (D : Diagram V L) (E : Diagram W M) (a : V ⊕ L) (b : W ⊕ M) :
    ¬ (disjointUnion D E).Linked (Sum.map Sum.inl Sum.inl a) (Sum.map Sum.inr Sum.inr b) := by
  have key : ∀ c, (disjointUnion D E).Linked (Sum.map Sum.inl Sum.inl a) c →
      ∃ a' : V ⊕ L, c = Sum.map Sum.inl Sum.inl a' := by
    intro c hc
    induction hc with
    | refl => exact ⟨a, rfl⟩
    | tail _ h ih =>
      obtain ⟨a', rfl⟩ := ih
      obtain ⟨x, hx, rfl⟩ := h
      obtain ⟨z, rfl⟩ := (Diagram.sumEquiv V W L M).surjective x
      rcases z with z | z
      · exact ⟨Diagram.vertexOf (D.pair z), by
          rw [disjointUnion, Diagram.sum_pair_inl, Diagram.vertexOf_sumEquiv_inl]⟩
      · rw [Diagram.vertexOf_sumEquiv_inr] at hx
        exact absurd hx (map_inr_ne_map_inl a' _)
  intro h
  obtain ⟨a', ha'⟩ := key _ h
  exact map_inr_ne_map_inl a' b ha'

/-- A disjoint union of two graphs that are not empty is not connected. -/
theorem not_connected (D : Diagram V L) (E : Diagram W M) [Nonempty (V ⊕ L)] [Nonempty (W ⊕ M)] :
    ¬ (disjointUnion D E).Connected := fun h =>
  not_linked D E (Classical.arbitrary _) (Classical.arbitrary _) (h.2 _ _)

open FiniteTypeFoundations

/-- In the algebra of coloured diagrams the disjoint union is the product, every leg keeping its
colour. -/
theorem of_disjointUnion (R : Type) [CommRing R] {C V W L M : Type} [Fintype V] [Fintype W]
    [Fintype L] [Fintype M] (D : Diagram V L) (E : Diagram W M) (c : L → C) (d : M → C) :
    DiagramSpace.of R (disjointUnion D E) (Sum.elim c d) =
      DiagramSpace.of R D c * DiagramSpace.of R E d :=
  (DiagramSpace.of_mul_of D c E d).symm

/-- The empty diagram is the unit of the algebra of coloured diagrams. -/
theorem of_empty (R : Type) [CommRing R] {C : Type} (c : Empty → C) :
    DiagramSpace.of R empty c = 1 := by
  rw [DiagramSpace.one_def]
  refine (DiagramSpace.of_map empty (Equiv.equivOfIsEmpty Empty (Fin 0))
    (Equiv.equivOfIsEmpty Empty (Fin 0)) c Fin.elim0 fun l => l.elim).symm.trans ?_
  exact congrArg (fun D => DiagramSpace.of R D Fin.elim0)
    (Diagram.ext fun x => by rcases x with ⟨v, _⟩ | l <;> [exact v.elim0; exact l.elim0])

end Published2.JacobiDiagram.DisjointUnionSanity
