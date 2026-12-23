import Canon.Diagram.Witnesses.Standard
import Canon.Published2.LandoGraph
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the Lando graph
-/

namespace Published2.LandoGraph.Sanity

open Diagram

/-- A state of the trefoil with one circle. -/
abbrev state : Example.trefoilLeft.State := ![true, true, false]

/-- One step on the circles of this state. -/
abbrev step : Example.trefoilLeft.Dart → Example.trefoilLeft.Dart :=
  Example.trefoilLeft.smooth state ∘ Example.trefoilLeft.edge

theorem minimalPeriod_step (d : Example.trefoilLeft.Dart) : Function.minimalPeriod step d = 6 := by
  have h6 : ∀ d, step^[6] d = d := by decide
  have h3 : ∀ d, step^[3] d ≠ d := by decide
  have h2 : ∀ d, step^[2] d ≠ d := by decide
  have h := Function.isPeriodicPt_minimalPeriod step d
  have hd := (show Function.IsPeriodicPt step 6 d from h6 d).minimalPeriod_dvd
  have h0 := Nat.le_of_dvd (by decide) hd
  interval_cases Function.minimalPeriod step d
  · exact absurd hd (by decide)
  · exact absurd (h.iterate 2) (h2 d)
  · exact absurd h (h2 d)
  · exact absurd h (h3 d)
  · exact absurd hd (by decide)
  · exact absurd hd (by decide)
  · rfl

/-- Example: for the state of the trefoil with the smoothings `B`, `B`, `A` the chord of the last
crossing is interlaced with the other two, and they are not interlaced with each other. -/
theorem interlaced_trefoil (c c' : Example.trefoilLeft.Crossing) :
    Interlaced Example.trefoilLeft state c c' ↔ (c.val = 2 ↔ c'.val ≠ 2) := by
  have h : Interlaced Example.trefoilLeft state c c' ↔
      ∃ d : Example.trefoilLeft.Dart, d.1 = c ∧ ∃ i : Fin 6, 0 < i ∧ (step^[i] d).1 = c' ∧
        ∃ j, i < j ∧ (step^[j] d).1 = c ∧ ∃ k, j < k ∧ (step^[k] d).1 = c' := by
    constructor
    · rintro ⟨d, i, j, k, hi, hij, hjk, hk, h, hi', hj', hk'⟩
      rw [minimalPeriod_step] at hk
      exact ⟨d, h, ⟨i, by omega⟩, hi, hi', ⟨j, by omega⟩, hij, hj', ⟨k, hk⟩, hjk, hk'⟩
    · rintro ⟨d, h, i, hi, hi', j, hij, hj', k, hjk, hk'⟩
      exact ⟨d, i, j, k, hi, hij, hjk, (minimalPeriod_step d).symm ▸ k.2, h, hi', hj', hk'⟩
  rw [h]
  clear h
  revert c c'
  decide +kernel

/-- There are interlaced chords. -/
theorem exists_interlaced : ∃ (D : PD) (s : D.State) (c c' : D.Crossing), Interlaced D s c c' :=
  ⟨_, _, (2 : Fin 3), (0 : Fin 3), (interlaced_trefoil _ _).2 (by decide)⟩

/-- Example: all three crossings of the trefoil are vertices of the Lando graph of this state, which
is a star with the last crossing in the middle. -/
theorem adj_trefoil (c c' : Example.trefoilLeft.Crossing) :
    ∃ h h', (graph Example.trefoilLeft state).Adj ⟨c, h⟩ ⟨c', h'⟩ ↔ (c.val = 2 ↔ c'.val ≠ 2) := by
  have h : ∀ c, Example.trefoilLeft.dartCircle state (c, 0) =
      Example.trefoilLeft.dartCircle state (c, 2) := by decide +kernel
  refine ⟨h c, h c', (and_iff_right_of_imp ?_).trans (interlaced_trefoil c c')⟩
  intro h1 h2
  obtain rfl : c = c' := congrArg Subtype.val h2
  exact not_iff_self ((interlaced_trefoil c c).1 h1).symm

/-- A Lando graph can have different vertices that are not joined by an edge. -/
theorem exists_not_adj : ∃ (D : PD) (s : D.State) (v w : _), v ≠ w ∧ ¬ (graph D s).Adj v w :=
  have ⟨h, h', hadj⟩ := adj_trefoil (0 : Fin 3) (1 : Fin 3)
  ⟨_, _, _, _, fun e => Fin.zero_ne_one (congrArg Subtype.val e), hadj.not.2 (by decide)⟩

/-- Example: no crossing of the trefoil has both ends on one circle of the state with three circles,
so its Lando graph has no vertices. -/
theorem isEmpty_trefoil : IsEmpty {c : Example.trefoilLeft.Crossing //
    Example.trefoilLeft.dartCircle (fun _ => false) (c, 0) =
      Example.trefoilLeft.dartCircle (fun _ => false) (c, 2)} :=
  ⟨by decide +kernel⟩

end Published2.LandoGraph.Sanity
