import Canon.Lemmas.Links2.Graph.Edge
import Canon.Lemmas.Links2.Graph.Examples
import Canon.Published2.GraphMap.Edge
import Mathlib.Data.Set.Card

/-!
# Tests for the edges of a graph

The rose with two petals has two edges, although they have the same ends.  Every edge carries
exactly two oriented edges.
-/

namespace Published2.Graph.EdgeSanity

/-- Example. The two directions of a loop are one edge. -/
theorem edge_eq : edge (rose Bool) (false, true) = edge (rose Bool) (false, false) :=
  (edge_eq_edge_iff (rose Bool)).2 (.inr rfl)

/-- Non-example. The two loops are different edges, although their ends are the same. -/
theorem edge_ne : edge (rose Bool) (false, true) ≠ edge (rose Bool) (true, true) := fun h => by
  simpa [rose] using (edge_eq_edge_iff (rose Bool)).1 h

/-- Value. The rose with two petals has two edges. -/
theorem card_edge : Nat.card (Edge (rose Bool)) = 2 := by
  have h : Function.Bijective fun b : Bool => edge (rose Bool) (b, true) := by
    refine ⟨fun a b hab => ?_, fun x => ?_⟩
    · simpa [rose, eq_comm] using (edge_eq_edge_iff (rose Bool)).1 hab
    · obtain ⟨⟨a, b⟩, rfl⟩ := edge_surjective (rose Bool) x
      refine ⟨a, (edge_eq_edge_iff (rose Bool)).2 ?_⟩
      cases b <;> simp [rose]
  rw [← Nat.card_eq_of_bijective _ h, Nat.card_eq_fintype_card, Fintype.card_bool]

variable {V L : Type*} (Γ : LinkGraph V L)

/-- Property. Two oriented edges lie on one edge exactly if they are equal or each other's
reverse, and every edge carries an oriented edge. -/
theorem edge_spec : (∀ e e', edge Γ e = edge Γ e' ↔ e' = e ∨ e' = Γ.reverse e) ∧
    Function.Surjective (edge Γ) :=
  ⟨fun _ _ => edge_eq_edge_iff Γ, edge_surjective Γ⟩

/-- Property. Every edge carries exactly two oriented edges. -/
theorem ncard_oriented (x : Edge Γ) : {e | edge Γ e = x}.ncard = 2 := by
  obtain ⟨e, rfl⟩ := edge_surjective Γ x
  have h : {e' | edge Γ e' = edge Γ e} = {e, Γ.reverse e} := by
    ext e'
    rw [Set.mem_ofPred_eq, eq_comm, edge_eq_edge_iff]
    rfl
  rw [h, Set.ncard_pair (Γ.reverse_ne e).symm]

end Published2.Graph.EdgeSanity
