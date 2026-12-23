import Canon.Published2.ChordDiagram.Crossed
import Canon.ChordDiagram.Space
import Canon.Lemmas.ChordDiagram.Order

/-!
# Tests for the chord diagram with two crossing chords

It is the only chord diagram of order two without an isolated chord.
-/

namespace Published2.CrossedChordsTests

open CrossedChords ChordDiagram

/-- There are two chord diagrams of order two: the one with two crossing chords and the one with two
parallel chords. -/
theorem order_eq_two_iff (D : OnCircles 1) :
    D.order = 2 ↔ D = crossed ∨ D = .mk ![[0, 0, 1, 1]] (by decide) := by
  have key : OnCircles.ofOrder 1 2 = {crossed, .mk ![[0, 0, 1, 1]] (by decide)} := by decide
  rw [← OnCircles.mem_ofOrder, key, Finset.mem_insert, Finset.mem_singleton]

/-- No chord of the diagram is isolated: the two chords cross. -/
theorem not_hasIsolatedChord_crossed : ¬ crossed.HasIsolatedChord := by
  decide

/-- The chords of the other diagram of order two are isolated. -/
theorem eq_crossed_iff (D : OnCircles 1) : D = crossed ↔ D.order = 2 ∧ ¬ D.HasIsolatedChord := by
  refine ⟨?_, fun ⟨h, h'⟩ => ?_⟩
  · rintro rfl
    exact ⟨by decide, by decide⟩
  · obtain rfl | rfl := (order_eq_two_iff D).1 h
    · rfl
    · exact absurd (by decide) h'

end Published2.CrossedChordsTests
