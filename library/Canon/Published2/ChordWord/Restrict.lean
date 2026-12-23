/-
The subdiagrams of a chord diagram.
-/
import Canon.Published2.ChordWord

/-!
# Subdiagrams of a chord diagram

A set `J` of chords of a chord diagram `D` gives the diagram `D_J` that consists of the chords of
`J`. The coproduct of chord diagrams is the sum of `D_J ⊗ D_K` over all sets `J`, with `K` the set
of the other chords.

## Main definition

* `Published2.ChordWord.restrict w J`: the words of the diagram with the chords of `J` alone.
-/

namespace Published2.ChordWord

variable {L C α : Type*} [Fintype L] [Fintype C] [DecidableEq α]

private theorem count_filterMap {β : Type*} [DecidableEq β] {g : α → Option β} {a : α} {b : β}
    (h : ∀ x, g x = some b ↔ x = a) (l : List α) : (l.filterMap g).count b = l.count a := by
  rw [List.count_eq_countP, List.count_eq_countP, List.countP_filterMap]
  refine List.countP_congr fun x _ => ?_
  rw [beq_iff_eq, ← h x]
  cases g x <;> simp

/-- The **subdiagram** `D_J` of a chord diagram `D` that consists of the chords in the set `J`: all
other chords are deleted, and the ends of the chords in `J` keep their order along every line and
every circle.

See more: cdm-vassiliev-book p.108
Convention: the diagram lies on any finite families of lines and circles and is given by the words of the names of its chords, from which all letters that are not in `J` are deleted. -/
def restrict (w : ChordWord L C α) (J : Finset α) : ChordWord L C J where
  word c := (w.word c).filterMap fun a => if h : a ∈ J then some ⟨a, h⟩ else none
  count_eq_two a := by
    rw [← w.count_eq_two a]
    refine Finset.sum_congr rfl fun c _ => ?_
    refine count_filterMap (fun x => ?_) _
    by_cases h : x ∈ J
    · rw [dif_pos h, Option.some_inj, Subtype.ext_iff]
    · rw [dif_neg h]
      exact ⟨nofun, fun e => absurd (e ▸ a.2) h⟩

end Published2.ChordWord
