import Canon.Lemmas.Links2.Graph.SmallMaps
import Canon.Lemmas.Links2.Graph.Turn
import Canon.Published2.GraphMap.Turn

/-!
# Tests for turns

The turns of an edge path of the rose with two petals are computed, and the derivative, an illegal
and a legal turn of the map `a ↦ b a b⁻¹ a`, `b ↦ a`.  A path is reduced exactly if it takes no
degenerate turn, and a map is efficient exactly if no edge runs over an illegal turn.
-/

namespace Published2.GraphMap.TurnSanity

/-- Value. The path `a b a⁻¹` takes the turns `{a⁻¹, b}` and `{b⁻¹, a⁻¹}`. -/
theorem turns_rose : Graph.turns (Graph.rose Bool) [(false, true), (true, true), (false, false)] =
    {s((false, false), (true, true)), s((true, false), (false, false))} := by
  rw [Graph.turns_cons_cons, Graph.turns_cons_cons, Graph.turns_singleton, insert_empty_eq]
  rfl

/-- Example and non-example. At a vertex of the triangle the edge that leaves it and the reverse of
the edge that arrives form a turn; two consecutive edges in the same direction do not. -/
theorem isTurn_triangle : Graph.IsTurn Graph.triangle s((0, true), (2, false)) ∧
    ¬ Graph.IsTurn Graph.triangle s((0, true), (1, true)) := by
  constructor
  · intro e he e' he'
    rcases Sym2.mem_iff.1 he with rfl | rfl <;> rcases Sym2.mem_iff.1 he' with rfl | rfl <;> rfl
  · intro h
    have := h (0, true) (Sym2.mem_mk_left _ _) (1, true) (Sym2.mem_mk_right _ _)
    simp [LinkGraph.source, Graph.triangle] at this

/-- Value. The derivative of the map `a ↦ b a b⁻¹ a`, `b ↦ a` takes `a` to `b`, `b` to `a`,
and both inverses to `a⁻¹`. -/
theorem derivative_exampleMap :
    exampleMap.derivative onEdge_exampleMap_ne_nil (false, true) = (true, true) ∧
      exampleMap.derivative onEdge_exampleMap_ne_nil (true, true) = (false, true) ∧
      exampleMap.derivative onEdge_exampleMap_ne_nil (false, false) = (false, false) ∧
      exampleMap.derivative onEdge_exampleMap_ne_nil (true, false) = (false, false) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every pair of oriented edges of a rose is a turn. -/
theorem isTurn_rose (t : Sym2 (Bool × Bool)) : Graph.IsTurn (Graph.rose Bool) t :=
  fun _ _ _ _ => rfl

/-- Example. The turn `{a⁻¹, b⁻¹}` is illegal. -/
theorem isIllegal_exampleMap :
    exampleMap.IsIllegal onEdge_exampleMap_ne_nil s((false, false), (true, false)) :=
  ⟨isTurn_rose _, 1, rfl⟩

/-- Non-example. The turn `{a, b}` is legal: its directions are exchanged. -/
theorem not_isIllegal_exampleMap :
    ¬ exampleMap.IsIllegal onEdge_exampleMap_ne_nil s((false, true), (true, true)) := by
  rintro ⟨-, n, hn⟩
  have h : ∀ n, s((false, true), (true, true)).map
      (exampleMap.derivative onEdge_exampleMap_ne_nil)^[n] =
        s((false, true), (true, true)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ', ← Sym2.map_map, ih]
      exact Sym2.eq_swap
  rw [h] at hn
  simp at hn

/-- Non-example. Only turns are illegal: the directions at the two ends of a segment are no turn,
although the map that runs along the segment and back takes them to the same direction. -/
theorem not_isIllegal_foldMap :
    foldMap.derivative onEdge_foldMap_ne_nil true = foldMap.derivative onEdge_foldMap_ne_nil false ∧
      ¬ foldMap.IsIllegal onEdge_foldMap_ne_nil s(true, false) := by
  refine ⟨rfl, fun ⟨ht, _⟩ => ?_⟩
  have := ht true (Sym2.mem_mk_left _ _) false (Sym2.mem_mk_right _ _)
  simp [LinkGraph.source, Graph.segment] at this

/-- Value. The images of the edges under the powers of `a ↦ a b`, `b ↦ a` take three turns. -/
theorem takenTurns_positiveMap : positiveMap.takenTurns =
    {s((false, false), (true, true)), s((true, false), (false, true)),
      s((false, false), (false, true))} := by
  have hf : ∀ e, positiveMap.onEdge e ≠ [] := by
    rintro ⟨_ | _, _ | _⟩ <;> simp [positiveMap]
  have ht : ∀ e, ∀ t ∈ Graph.turns (Graph.rose Bool) (positiveMap.onEdge e),
      t = s((false, false), (true, true)) := by
    rintro ⟨_ | _, _ | _⟩ t h <;>
      simp only [positiveMap, Graph.turns_cons_cons, Graph.turns_singleton, Set.mem_insert_iff,
        Set.mem_empty_iff_false, or_false] at h
    · exact h.trans Sym2.eq_swap
    · exact h
  ext t
  rw [mem_takenTurns_iff _ hf]
  constructor
  · rintro ⟨n, e, t, h, rfl⟩
    rw [ht e t h]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ', ← Sym2.map_map]
      rcases ih with h | h | h <;> rw [h]
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
      · exact .inr (.inl rfl)
  · have h : s((false, false), (true, true)) ∈
        Graph.turns (Graph.rose Bool) (positiveMap.onEdge (false, true)) := ⟨[], _, _, [], rfl, rfl⟩
    rintro (rfl | rfl | rfl)
    exacts [⟨0, _, _, h, rfl⟩, ⟨1, _, _, h, rfl⟩, ⟨2, _, _, h, rfl⟩]

variable {V L W K U J : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} {Θ : LinkGraph U J}

/-- Give-back. An edge path is reduced exactly if it takes no degenerate turn. -/
theorem isReduced_iff (p : List L) :
    Graph.IsReduced Γ p ↔ ∀ t ∈ Graph.turns Γ p, ¬ t.IsDiag :=
  Graph.isReduced_iff_turns Γ p

/-- The turns that an edge path takes are turns. -/
theorem isTurn_of_mem {x y : V} {p : List L} (hp : Graph.IsEdgePath Γ x p y) :
    ∀ t ∈ Graph.turns Γ p, Graph.IsTurn Γ t :=
  fun _ => Graph.isTurn_of_mem_turns Γ hp

/-- The chain rule for the derivative. -/
theorem derivative_comp (g : GraphMap Δ Θ) (f : GraphMap Γ Δ) (hg : ∀ e, g.onEdge e ≠ [])
    (hf : ∀ e, f.onEdge e ≠ []) (h : ∀ e, (g.comp f).onEdge e ≠ []) :
    (g.comp f).derivative h = g.derivative hg ∘ f.derivative hf :=
  funext (GraphMap.derivative_comp g f hg hf h)

/-- Give-back. A map is efficient exactly if no edge runs over an illegal turn. -/
theorem isEfficient_iff (f : GraphMap Γ Γ) (hf : ∀ e, f.onEdge e ≠ []) :
    f.IsEfficient ↔ ∀ e, ∀ t ∈ Graph.turns Γ (f.onEdge e), ¬ f.IsIllegal hf t :=
  f.isEfficient_iff_isIllegal hf

end Published2.GraphMap.TurnSanity
