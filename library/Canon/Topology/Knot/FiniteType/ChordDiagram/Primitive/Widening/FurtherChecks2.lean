import Canon.Topology.Knot.FiniteType.ChordDiagram.Primitive


noncomputable section

namespace ChordDiagramPrimitiveFurtherChecks2

open JacobiDiagram

theorem pair_mem {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y) (e : HalfEdge X Y)
    (he : e ∈ D.ends) : D.pair e ∈ D.ends := by
  by_contra hn
  have := (D.pair_eq_self (D.pair e)).2 hn
  rw [D.pair_pair] at this
  exact (D.pair_eq_self e).1 this.symm he

theorem reach_iff {X : TangleSkeleton} {Y : Type*} (D : JacobiDiagram X Y)
    (hD : ∀ x ∈ D.ends, x.isInner = false) {e : HalfEdge X Y} (he : e.isInner = false)
    (b : HalfEdge X Y) : Relation.ReflTransGen D.Adj e b ↔ b = e ∨ b = D.pair e := by
  have hp : (D.pair e).isInner = false := by
    by_cases hm : e ∈ D.ends
    · exact hD _ (pair_mem D e hm)
    · rw [(D.pair_eq_self e).2 hm]; exact he
  constructor
  · intro h
    induction h with
    | refl => exact .inl rfl
    | tail _ hbc ih =>
      rcases hbc with rfl | ⟨v, k, k', rfl, rfl⟩
      · rcases ih with rfl | rfl
        · exact .inr rfl
        · exact .inl (D.pair_pair e)
      · rcases ih with h | h <;> simp [← h, HalfEdge.isInner] at he hp
  · rintro (rfl | rfl)
    · exact .refl
    · exact .single (.inl rfl)

theorem degree_parallelChords :
    (LinearChordDiagram.isolatedChords 2).toClosed.1.degree = 2 := by
  decide

theorem components_ncard_parallelChords :
    (LinearChordDiagram.isolatedChords 2).toClosed.1.internalGraph.components.ncard = 2 := by
  set G := (LinearChordDiagram.isolatedChords 2).toClosed.1.internalGraph with hG
  have hE : G.ends = {.leg () 0, .leg () 1, .leg () 2, .leg () 3} := by rw [hG]; decide
  have hD : ∀ x ∈ G.ends, x.isInner = false := by rw [hE]; decide
  have c : ∀ a b : ℕ, G.pair (.leg () a) = .leg () b →
      {x | Relation.ReflTransGen G.Adj (.leg () a) x} = {.leg () a, .leg () b} := by
    intro a b h; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    rw [reach_iff _ hD rfl, h]
  have c0 := c 0 1 (by rw [hG]; decide)
  have c1 := c 1 0 (by rw [hG]; decide)
  have c2 := c 2 3 (by rw [hG]; decide)
  have c3 := c 3 2 (by rw [hG]; decide)
  have hc : G.components =
      {({.leg () 0, .leg () 1} : Set (HalfEdge (.twist 0) Unit)), {.leg () 2, .leg () 3}} := by
    ext S
    simp only [JacobiDiagram.components, hE, Finset.mem_insert, Finset.mem_singleton,
      Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨e, he, rfl⟩
      rcases he with rfl | rfl | rfl | rfl
      · exact .inl c0
      · exact .inl (c1.trans (Set.pair_comm _ _))
      · exact .inr c2
      · exact .inr (c3.trans (Set.pair_comm _ _))
    · rintro (rfl | rfl)
      · exact ⟨_, .inl rfl, c0.symm⟩
      · exact ⟨_, .inr (.inr (.inl rfl)), c2.symm⟩
  rw [hc, Set.ncard_pair]
  intro h
  have : (HalfEdge.leg () 0 : HalfEdge (.twist 0) Unit) ∈
      ({.leg () 2, .leg () 3} : Set (HalfEdge (.twist 0) Unit)) := h ▸ Or.inl rfl
  simp at this

theorem not_hasOneComponent_parallelChords :
    ¬ (LinearChordDiagram.isolatedChords 2).toClosed.1.internalGraph.HasOneComponent := by
  rw [JacobiDiagram.HasOneComponent, components_ncard_parallelChords]
  decide

end ChordDiagramPrimitiveFurtherChecks2
