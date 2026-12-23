import Canon.Published2.Graph.Core
import Canon.Published2.GraphMap.EdgePath.Sanity

/-!
# Tests for the core of a graph

The core of a segment is empty. Of two loops joined by an edge everything is in the core, also the
edge that joins them; without one of the loops the edge hangs on the other loop and is not in the
core.
-/

namespace Published2.Graph.CoreSanity

open EdgePathSanity

variable {V L : Type*} (Γ : LinkGraph V L)

/-- A closed path is cyclically reduced exactly if it is reduced when it is run through twice. -/
theorem isCyclicallyReduced_iff {p : List L} :
    IsCyclicallyReduced Γ p ↔ (∃ x, IsEdgePath Γ x p x) ∧ IsReduced Γ (p ++ p) := by
  rw [IsCyclicallyReduced, IsReduced, IsReduced, List.isChain_append]
  refine and_congr_right fun _ => ⟨fun h => ⟨h.1, h.1, fun x hx y hy => h.2 y hy x hx⟩,
    fun h => ⟨h.1, fun x hx y hy => h.2.2 y hy x hx⟩⟩

/-- It does not matter at which of its vertices a closed path starts. -/
theorem isCyclicallyReduced_rotate {p q : List L} (h : IsCyclicallyReduced Γ (p ++ q)) :
    IsCyclicallyReduced Γ (q ++ p) := by
  rcases eq_or_ne p [] with rfl | hp
  · simpa using h
  rcases eq_or_ne q [] with rfl | hq
  · simpa using h
  rw [isCyclicallyReduced_iff] at h ⊢
  obtain ⟨⟨x, h1⟩, h2⟩ := h
  obtain ⟨y, h3, h4⟩ := (isEdgePath_append Γ).1 h1
  refine ⟨⟨y, (isEdgePath_append Γ).2 ⟨x, h4, h3⟩⟩, ?_⟩
  have h5 : IsReduced Γ (p ++ q) := (List.isChain_append.1 h2).1
  have h6 : IsReduced Γ (q ++ p) := by
    rw [List.append_assoc, ← List.append_assoc q] at h2
    exact (List.isChain_append.1 (List.isChain_append.1 h2).2.1).1
  have h7 : IsReduced Γ (q ++ p ++ q) := List.IsChain.append_overlap h6 h5 hp
  rw [← List.append_assoc]
  exact List.IsChain.append_overlap h7 h6 hq

/-- The inverse of a cyclically reduced path is cyclically reduced. -/
theorem isCyclicallyReduced_inverse {p : List L} (h : IsCyclicallyReduced Γ p) :
    IsCyclicallyReduced Γ (inverse Γ p) := by
  rw [isCyclicallyReduced_iff] at h ⊢
  obtain ⟨⟨x, h1⟩, h2⟩ := h
  exact ⟨⟨x, h1.inverse⟩, inverse_append Γ p p ▸ (isReduced_inverse_iff Γ _).2 h2⟩

/-- The core is part of the graph. -/
theorem core_subset (A : Set L) : core Γ A ⊆ A := fun _ ⟨_, _, h, he⟩ => h _ he

/-- A larger graph has a larger core. -/
theorem core_mono {A B : Set L} (h : A ⊆ B) : core Γ A ⊆ core Γ B :=
  fun _ ⟨p, hp, hA, he⟩ => ⟨p, hp, fun e he => h (hA e he), he⟩

/-- The core is its own core. -/
theorem core_core (A : Set L) : core Γ (core Γ A) = core Γ A :=
  (core_subset Γ _).antisymm fun _ ⟨p, hp, hA, he⟩ => ⟨p, hp, fun _ h => ⟨p, hp, hA, h⟩, he⟩

/-- The core of a subgraph is a subgraph: with an edge it contains the reverse of that edge. -/
theorem reverse_mem_core {A : Set L} (hA : ∀ e ∈ A, Γ.reverse e ∈ A) {e : L} (he : e ∈ core Γ A) :
    Γ.reverse e ∈ core Γ A := by
  obtain ⟨p, hp, h, he⟩ := he
  refine ⟨inverse Γ p, isCyclicallyReduced_inverse Γ hp, ?_, ?_⟩
  · simp only [inverse, List.mem_reverse, List.mem_map]
    rintro _ ⟨e', h', rfl⟩
    exact hA _ (h _ h')
  · simp only [inverse, List.mem_reverse, List.mem_map]
    exact ⟨e, he, rfl⟩

/-- No edge of the core ends at a vertex where the core does not go on. -/
theorem exists_next {A : Set L} {e : L} (he : e ∈ core Γ A) :
    ∃ e' ∈ core Γ A, Γ.source e' = Γ.target e ∧ e' ≠ Γ.reverse e := by
  obtain ⟨p, hp, h, he⟩ := he
  obtain ⟨q, r, rfl⟩ := List.append_of_mem he
  have h1 := isCyclicallyReduced_rotate Γ hp
  rw [List.cons_append] at h1
  cases hr : r ++ q with
  | nil =>
    rw [hr] at h1
    obtain ⟨⟨x, h2, h3⟩, -⟩ := h1
    exact ⟨e, ⟨_, hp, h, he⟩, h2.trans h3.symm, (Γ.reverse_ne e).symm⟩
  | cons e' s =>
    rw [hr] at h1
    obtain ⟨⟨x, -, h2, -⟩, h3, -⟩ := h1
    have h4 : e' ∈ r ++ q := hr ▸ List.mem_cons_self
    exact ⟨e', ⟨_, hp, h, by simp at h4 ⊢; tauto⟩, h2, (List.isChain_cons_cons.1 h3).1⟩

/-! ### Values -/

/-- The core of a segment is empty. -/
theorem core_segment : core segment Set.univ = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun e he => ?_
  obtain ⟨e', -, h1, h2⟩ := exists_next segment he
  clear he
  revert h1 h2
  simp only [segment, LinkGraph.source]
  revert e e'
  decide

/-- Two loops joined by an edge: the edge `0` is a loop at the vertex `false`, the edge `1` is a
loop at the vertex `true`, and the edge `2` leads from `false` to `true`. -/
def handcuffs : LinkGraph Bool (Fin 3 × Bool) where
  reverse e := (e.1, !e.2)
  reverse_reverse e := by simp
  reverse_ne e h := by simpa using congrArg Prod.snd h
  target e := if e.1 = 2 then e.2 else e.1 = 1

/-- The edge that joins the two loops is in the core, although its removal separates the graph. -/
theorem core_handcuffs : core handcuffs Set.univ = Set.univ := by
  have h : ∀ e, e.2 = true → e ∈ core handcuffs Set.univ := by
    intro e he
    refine ⟨[(0, true), (2, true), (1, true), (2, false)], ⟨⟨false, ?_⟩, ?_, ?_⟩,
      fun _ _ => Set.mem_univ _, ?_⟩
    · simp [IsEdgePath, handcuffs, LinkGraph.source]
    · simp [IsReduced, handcuffs]
    · simp [handcuffs]
    · revert e
      decide
  refine Set.eq_univ_of_forall fun e => ?_
  rcases e with ⟨i, _ | _⟩
  · exact reverse_mem_core handcuffs (fun _ _ => Set.mem_univ _) (h (i, true) rfl)
  · exact h _ rfl

/-- If one of the loops is left out, then the edge that led to it is not in the core, but the other
loop is. -/
theorem core_handcuffs_of_ne : core handcuffs {e | e.1 ≠ 1} = {e | e.1 = 0} := by
  have h : ∀ e ∈ core handcuffs {e | e.1 ≠ 1}, e.2 = true → e.1 = 0 := by
    intro e he
    obtain ⟨e', he', h1, h2⟩ := exists_next handcuffs he
    have h3 : e.1 ≠ 1 := core_subset _ _ he
    have h4 : e'.1 ≠ 1 := core_subset _ _ he'
    intro hb
    have h5 : e.1 = 0 ∨ e.1 = 2 := by omega
    refine h5.resolve_right fun h => ?_
    have h6 : e'.1 = 0 ∨ e'.1 = 2 := by omega
    simp only [handcuffs, LinkGraph.source, h, hb] at h1 h2
    rcases h6 with h6 | h6
    · simp [h6] at h1
    · exact h2 (Prod.ext h6 (by simpa [h6] using h1))
  have hA : ∀ e ∈ {e : Fin 3 × Bool | e.1 ≠ 1}, handcuffs.reverse e ∈ {e | e.1 ≠ 1} :=
    fun _ h => h
  refine Set.Subset.antisymm (fun e he => ?_) ?_
  · rcases e with ⟨i, _ | _⟩
    · exact h (i, true) (reverse_mem_core handcuffs hA he) rfl
    · exact h _ he rfl
  · rintro ⟨i, b⟩ (rfl : i = 0)
    refine ⟨[(0, b)], ⟨⟨false, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    all_goals simp [IsEdgePath, IsReduced, handcuffs, LinkGraph.source]

end Published2.Graph.CoreSanity
