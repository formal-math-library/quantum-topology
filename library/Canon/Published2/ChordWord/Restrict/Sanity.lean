import Canon.Published2.ChordWord.Restrict
import Canon.ChordDiagram.Coproduct

/-!
# Tests for the subdiagrams of a chord diagram
-/

namespace Published2.ChordWord.Restrict.Sanity

variable {L C α : Type*} [Fintype L] [Fintype C] [DecidableEq α]

/-- The words of the subdiagram are the words of the diagram without the letters of the other
chords. -/
theorem map_word_restrict (w : ChordWord L C α) (J : Finset α) (c : L ⊕ C) :
    ((w.restrict J).word c).map Subtype.val = (w.word c).filter (· ∈ J) := by
  change ((w.word c).filterMap _).map _ = _
  induction w.word c with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ J
    · rw [List.filterMap_cons_some (dif_pos h), List.map_cons, ih,
        List.filter_cons_of_pos (by simpa using h)]
    · rw [List.filterMap_cons_none (dif_neg h), ih, List.filter_cons_of_neg (by simpa using h)]

/-- On circles it is the subdiagram of the library for Gauss codes. -/
theorem map_word_restrict_inr {k : ℕ} (w : ChordWord (Fin 0) (Fin k) ℕ) (J : Finset ℕ) (c : Fin k) :
    ((w.restrict J).word (.inr c)).map Subtype.val =
      ChordDiagram.restrict (fun c => w.word (.inr c)) J c :=
  map_word_restrict w J (.inr c)

/-- The subdiagram of all chords is the diagram itself. -/
theorem map_word_restrict_univ [Fintype α] (w : ChordWord L C α) (c : L ⊕ C) :
    ((w.restrict Finset.univ).word c).map Subtype.val = w.word c := by
  rw [map_word_restrict, List.filter_eq_self]
  simp

/-- The subdiagram without chords has empty words. -/
theorem word_restrict_empty (w : ChordWord L C α) (c : L ⊕ C) : (w.restrict ∅).word c = [] := by
  rw [← List.map_eq_nil_iff (f := Subtype.val), map_word_restrict]
  simp

/-- If the chords `0`, `1` and `2` have the word `0 1 2 0 1 2`, then the word of the chords `0` and
`2` is `0 2 0 2`: two chords that cross. -/
theorem word_restrict_pair (w : ChordWord (Fin 1) (Fin 0) (Fin 3))
    (hw : w.word (.inl 0) = [0, 1, 2, 0, 1, 2]) :
    ((w.restrict {0, 2}).word (.inl 0)).map Subtype.val = [0, 2, 0, 2] := by
  rw [map_word_restrict, hw]
  decide

end Published2.ChordWord.Restrict.Sanity
