import Canon.Diagram.Skein
import Canon.Diagram.Witnesses.Standard
import Canon.LinkPoly.Conway
import Canon.Published3.Diagram.BadCrossings
import Mathlib.Tactic

/-!
# Tests of the bad crossings

Changing a bad crossing makes it good and keeps the others. The trefoil has two bad crossings for
one of its base points; after they are changed the Conway polynomial is that of the unknot. The Hopf
link has one bad crossing for every choice of the base points.
-/

namespace Published3.BadCrossingsSanity

open Diagram Diagram.Example

variable {D : PD} {l : List D.Dart}

/-- A crossing is bad if and only if it is met and the strand that is met first passes below. -/
theorem mem_badCrossings {c : D.Crossing} :
    c ∈ badCrossings D l ↔ ∃ a, firstPassage D l c = some a ∧ D.isOver a = false := by
  simp [badCrossings]

/-- Changing a bad crossing makes it good, and the other crossings stay as they are. -/
theorem mem_badCrossings_crossingChange {c : D.Crossing} (h : c ∈ badCrossings D l)
    (c' : D.Crossing) :
    c' ∈ badCrossings (D.crossingChange c) l ↔ c' ≠ c ∧ c' ∈ badCrossings D l := by
  have h1 (a : D.Dart) (ha : firstPassage D l c' = some a) :
      (D.crossingChange c).isOver a = if c' = c then !D.isOver a else D.isOver a := by
    have hac : a.1 = c' := by simpa using List.find?_some ha
    rw [← hac]
    rfl
  refine (mem_badCrossings (D := D.crossingChange c)).trans ?_
  rw [mem_badCrossings] at h ⊢
  obtain ⟨b, hb, hu⟩ := h
  by_cases hc : c' = c
  · subst hc
    refine iff_of_false ?_ fun h' => h'.1 rfl
    rintro ⟨a, ha, hv⟩
    obtain rfl : b = a := Option.some.inj (hb.symm.trans ha)
    rw [h1 b ha, if_pos rfl, hu] at hv
    cases hv
  · refine ⟨?_, ?_⟩
    · rintro ⟨a, ha, hv⟩
      exact ⟨hc, a, ha, by rwa [h1 a ha, if_neg hc] at hv⟩
    · rintro ⟨-, a, ha, hv⟩
      exact ⟨a, ha, by rwa [h1 a ha, if_neg hc]⟩

/-- In an ascending diagram every crossing that is met is bad. -/
theorem mem_badCrossings_of_isAscending {o : D.Orientation} (h : IsAscending D o l)
    {c : D.Crossing} {a : D.Dart} (ha : firstPassage D l c = some a) : c ∈ badCrossings D l :=
  mem_badCrossings.2 ⟨a, ha, h.2 c a ha⟩

/-- The standard diagram of the trefoil has two bad crossings for the base point on the arc that
starts at the dart `(2, 3)`. -/
theorem badCrossings_trefoil :
    badCrossings trefoilLeft [((2 : Fin 3), (3 : ZMod 4))] = {(1 : Fin 3), (2 : Fin 3)} := by
  decide +kernel

/-- When they are changed, the diagram has no bad crossing, and the Conway polynomial is that of
the unknot. -/
theorem conway_trefoil :
    badCrossings ((trefoilLeft.crossingChange (1 : Fin 3)).crossingChange (2 : Fin 3))
        [((2 : Fin 3), (3 : ZMod 4))] = ∅ ∧
      ∀ k ≤ 3, LinkPoly.conway.coeff
        ((trefoilLeft.crossingChange (1 : Fin 3)).crossingChange (2 : Fin 3))
        ((trefoilLeftOrientation.crossingChange (1 : Fin 3)).crossingChange (2 : Fin 3)) k =
          if k = 0 then 1 else 0 := by
  decide +kernel

/-- The Hopf link has one bad crossing for every choice of ordered base points. -/
theorem card_badCrossings_hopf : ∀ d d', IsBasePoints hopf hopfOrientation [d, d'] →
    (badCrossings hopf [d, d']).card = 1 := by
  decide +kernel

end Published3.BadCrossingsSanity
