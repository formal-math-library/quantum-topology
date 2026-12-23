/-
Double occurrence words.
-/
import Mathlib.Data.List.Count

/-!
# Double occurrence words

A chord diagram is written as a word: name the chords and read off their names at the ends of the
chords in the order of the line or circle. Each name is read twice.

## Main definition

* `Published2.ChordDiagram.IsDoubleOccurrence w`: each letter of the word `w` occurs exactly twice.
-/

namespace Published2.ChordDiagram

/-- A finite word is a **double occurrence word** if each letter that occurs in it occurs at exactly
two places. Up to renaming the letters, such a word is a chord diagram on the line: its chords are
the letters, and the two places of a letter are the ends of the chord.

See more: cdm-vassiliev-book p.119
See more: cdm-vassiliev-book p.115
See more: cdm-vassiliev-book p.116
Convention: the letters are taken from any alphabet, and only those that occur are chords; the empty word is allowed. -/
def IsDoubleOccurrence {α : Type*} [DecidableEq α] (w : List α) : Prop :=
  ∀ a ∈ w, w.count a = 2

end Published2.ChordDiagram
