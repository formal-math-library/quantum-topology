import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.Graph.Subdivision
import Canon.Published2.GraphMap.Tight

/-!
# Tests for tight maps of graphs

The map `a ↦ b a b⁻¹ a`, `b ↦ a` of the rose with two petals is tight, its composite with a map that
takes both petals to one edge is not.  A map is tight exactly if it is injective near each point at
which an edge is cut: the two strands that start there lie over different edges.
-/

namespace Published2.GraphMap.TightSanity

/-- Example. The map `a ↦ b a b⁻¹ a`, `b ↦ a` is tight. -/
theorem isTight_exampleMap : exampleMap.IsTight := by
  rintro ⟨_ | _, _ | _⟩ <;> simp [Graph.IsReduced, exampleMap, Graph.rose]

/-- Example. The map of a segment to one of its ends is tight: it is constant on the edge. -/
theorem exists_isTight_const :
    ∃ f : GraphMap Graph.segment Graph.segment, f.IsTight ∧ ∀ e, f.onEdge e = [] :=
  ⟨⟨fun _ => true, fun _ => [], fun _ => rfl, fun _ => rfl⟩, fun _ => .nil, fun _ => rfl⟩

/-- Non-example. No map that takes a petal to `a a⁻¹ b` is tight. -/
theorem not_isTight (f : GraphMap (Graph.rose Bool) (Graph.rose Bool))
    (hf : f.onEdge (true, true) = [(false, true), (false, false), (true, true)]) :
    ¬ f.IsTight := fun h => by
  have := h (true, true)
  simp [hf, Graph.IsReduced, Graph.rose] at this

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K}

/-- Give-back. A map is tight exactly if it is injective near the points that cut the edges: two
strands that start at such a point and lie over the same oriented edge are equal. -/
theorem isTight_iff_injective (f : GraphMap Γ Δ) : f.IsTight ↔
    ∀ s t : f.Strand, 0 < s.index → f.subdivision.source s = f.subdivision.source t →
      f.over s = f.over t → s = t := by
  have key : ∀ (e : L) (i : ℕ) (hi : i + 1 < (f.onEdge e).length)
      (ht : (f.onEdge e).length - (i + 1) < (f.onEdge (Γ.reverse e)).length),
      f.over ⟨Γ.reverse e, (f.onEdge e).length - (i + 1), ht⟩ = Δ.reverse (f.onEdge e)[i] :=
    fun e i hi ht => by
      have h : (f.onEdge e).length - 1 - ((f.onEdge e).length - (i + 1)) = i := by omega
      simp only [over, getElem_onEdge_reverse, h]
  constructor
  · rintro h ⟨e, _ | i, hi⟩ ⟨e', j, hj⟩ hs hst hov
    · exact absurd hs (lt_irrefl 0)
    · rcases (f.source_subdivision_eq_iff _ _).1 hst with ⟨h0, -⟩ | ⟨-, h0 | ⟨he, hj'⟩⟩
      · exact absurd h0 (Nat.succ_ne_zero i)
      · exact h0.symm
      · dsimp only at he hj'
        subst he hj'
        rw [key e i hi] at hov
        exact absurd hov ((List.isChain_iff_getElem.1 (h e)) i hi)
  · intro h e
    refine List.isChain_iff_getElem.2 fun i hi hov => ?_
    have ht : (f.onEdge e).length - (i + 1) < (f.onEdge (Γ.reverse e)).length := by
      rw [f.length_onEdge_reverse]
      omega
    have h' := h ⟨e, i + 1, hi⟩ ⟨Γ.reverse e, (f.onEdge e).length - (i + 1), ht⟩ (Nat.succ_pos i)
      ((f.source_subdivision_eq_iff _ _).2 (.inr ⟨Nat.succ_pos i, .inr ⟨rfl, rfl⟩⟩))
      (hov.trans (key e i hi ht).symm)
    exact Γ.reverse_ne e (congrArg Strand.edge h').symm

end Published2.GraphMap.TightSanity
