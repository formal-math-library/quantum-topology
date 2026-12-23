/-
Tests for stability of a graph at a depth.
-/
import Canon.SmallIndexSubfactors.StableAtDepth
import Canon.PrincipalGraph.Haagerup
import Mathlib.Tactic

/-!
# Tests for stability at a depth

* The definition amounts to the three prohibitions: splitting, merging, multiple edges.
* Examples: the half-line is stable at every depth; the Haagerup graph is stable before its
  branch, past it and at its last depth, but not at the branch; a vertex of the upper depth may
  be isolated.
* Non-examples: the dual Haagerup graph at depth four, a split, a merge and a double edge.
-/

namespace SmallIndexSubfactors.StableAtDepthSanity

/-- Stability is the absence of splits, merges and multiple edges between the two depths. -/
theorem isStableAtDepth_iff {V : Type*} (adj : V → V → ℕ) (depth : V → ℕ) (k : ℕ) :
    IsStableAtDepth adj depth k ↔
      (∀ v w w', depth v = k → depth w = k + 1 → depth w' = k + 1 → adj v w ≠ 0 →
          adj v w' ≠ 0 → w = w') ∧
        (∀ v v' w, depth v = k → depth v' = k → depth w = k + 1 → adj v w ≠ 0 →
          adj v' w ≠ 0 → v = v') ∧
        ∀ v w, depth v = k → depth w = k + 1 → adj v w ≤ 1 := by
  constructor
  · intro h
    refine ⟨fun v w w' hv hw hw' a a' => (h v v w w' hv hv hw hw' a a').1.1 rfl,
      fun v v' w hv hv' hw a a' => (h v v' w w hv hv' hw hw a a').1.2 rfl, fun v w hv hw => ?_⟩
    by_cases a : adj v w = 0
    · omega
    · exact (h v v w w hv hv hw hw a a).2.le
  · rintro ⟨hs, hm, h1⟩ v v' w w' hv hv' hw hw' a a'
    refine ⟨⟨fun e => hs v w w' hv hw hw' a (e ▸ a'),
      fun e => hm v v' w hv hv' hw a (e ▸ a')⟩, ?_⟩
    have := h1 v w hv hw
    omega

/-- Example. The half-line is stable at every depth. -/
theorem isStableAtDepth_halfLine (k : ℕ) :
    IsStableAtDepth (fun i j : ℕ => if i + 1 = j ∨ j + 1 = i then 1 else 0) id k := by
  intro v v' w w' hv hv' hw hw' a a'
  simp only [id_eq] at hv hv' hw hw'
  refine ⟨⟨fun _ => by omega, fun _ => by omega⟩, if_pos (by omega)⟩

/-- Example. Edges inside one depth play no part. -/
theorem isStableAtDepth_loops :
    IsStableAtDepth (fun _ _ : Bool => 1) (fun b => if b then 1 else 0) 0 := by
  simp [IsStableAtDepth]

/-- The depths of the vertices of the Haagerup graph. -/
def haagerupDepth : Fin 10 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 4, 5, 6]

/-- Example. Past its branch point the Haagerup graph is stable. -/
theorem isStableAtDepth_haagerup :
    IsStableAtDepth PointedGraph.haagerup.adj haagerupDepth 4 ∧
      IsStableAtDepth PointedGraph.haagerup.adj haagerupDepth 5 := by
  refine ⟨(isStableAtDepth_iff _ _ _).2 ⟨?_, ?_, ?_⟩,
    (isStableAtDepth_iff _ _ _).2 ⟨?_, ?_, ?_⟩⟩ <;>
    decide +kernel

/-- Example. Before its branch point the Haagerup graph is stable: a single depth is asked. -/
theorem isStableAtDepth_haagerup_two :
    IsStableAtDepth PointedGraph.haagerup.adj haagerupDepth 2 := by
  refine (isStableAtDepth_iff _ _ _).2 ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Example. At its last depth the Haagerup graph is stable: a vertex need not have an edge
upwards. -/
theorem isStableAtDepth_haagerup_last :
    IsStableAtDepth PointedGraph.haagerup.adj haagerupDepth 6 := by
  refine (isStableAtDepth_iff _ _ _).2 ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- Example. One edge beside a vertex of the upper depth without neighbours. -/
theorem isStableAtDepth_isolated :
    IsStableAtDepth (fun i j : Fin 3 => if i ≠ 2 ∧ j ≠ 2 ∧ i ≠ j then 1 else 0) ![0, 1, 1] 0 := by
  unfold IsStableAtDepth
  decide

/-- Non-example. At its branch point the Haagerup graph is not stable: it splits. -/
theorem not_isStableAtDepth_haagerup :
    ¬ IsStableAtDepth PointedGraph.haagerup.adj haagerupDepth 3 := by
  intro h
  have := (h 3 3 4 7 rfl rfl rfl rfl (by decide) (by decide)).1.1 rfl
  exact absurd this (by decide)

/-- Non-example. The dual Haagerup graph is not stable at depth four. -/
theorem not_isStableAtDepth_haagerupDual :
    ¬ IsStableAtDepth PointedGraph.haagerupDual.adj ![0, 1, 2, 3, 4, 4, 5, 5] 4 := by
  intro h
  have := (h 4 4 6 7 rfl rfl rfl rfl (by decide) (by decide)).1.1 rfl
  exact absurd this (by decide)

/-- Non-example. Two vertices of one depth merging in one vertex of the next. -/
theorem not_isStableAtDepth_merge :
    ¬ IsStableAtDepth (fun i j : Fin 3 => if i ≠ 2 ∧ j = 2 then 1 else 0) ![0, 0, 1] 0 := by
  intro h
  have := (h 0 1 2 2 rfl rfl rfl rfl (by decide) (by decide)).1.2 rfl
  exact absurd this (by decide)

/-- Non-example. A double edge. -/
theorem not_isStableAtDepth_double :
    ¬ IsStableAtDepth (fun _ _ : Fin 2 => 2) ![0, 1] 0 := by
  intro h
  exact absurd (h 0 0 1 1 rfl rfl rfl rfl (by decide) (by decide)).2 (by decide)

end SmallIndexSubfactors.StableAtDepthSanity
