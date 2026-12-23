/-
Tests for double occurrence words.
-/
import Canon.ChordDiagram.Circles
import Canon.Published2.ChordDiagram.DoubleOccurrence
import Canon.Published2.ChordWord
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

/-!
# Tests for `Published2.ChordDiagram.IsDoubleOccurrence`

* Examples: the words of two crossing and of two parallel chords, and the empty word.
* Non-examples: a letter that occurs once, three times or four times.
* Links: those in which every letter of the alphabet occurs are the words of the chord diagrams on a
  line, and for natural numbers they are the Gauss codes of the chord diagrams on one circle.
* Properties: the length is twice the number of letters; each place has exactly one partner; the
  order of the letters and their names do not matter.
-/

namespace Published2.ChordDiagram.DoubleOccurrenceSanity

variable {α : Type*} [DecidableEq α]

/-- Examples. -/
theorem isDoubleOccurrence_examples :
    IsDoubleOccurrence ([] : List ℕ) ∧ IsDoubleOccurrence [0, 1, 0, 1] ∧
      IsDoubleOccurrence [true, false, false, true] := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold IsDoubleOccurrence <;> decide

/-- Non-examples. -/
theorem not_isDoubleOccurrence_examples :
    ¬ IsDoubleOccurrence [0, 1, 0] ∧ ¬ IsDoubleOccurrence [0, 1, 0, 1, 1] ∧
      ¬ IsDoubleOccurrence [0, 0, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩ <;> unfold IsDoubleOccurrence <;> decide

/-- Link. The words of the chord diagrams on one line whose chords are named by `α` are the double
occurrence words in which each of these names occurs. -/
theorem exists_chordWord_iff (w : List α) :
    (∃ v : ChordWord (Fin 1) (Fin 0) α, v.word (.inl 0) = w) ↔
      IsDoubleOccurrence w ∧ ∀ a, a ∈ w := by
  constructor
  · rintro ⟨v, rfl⟩
    have h (a : α) : (v.word (.inl 0)).count a = 2 := by simpa using v.count_eq_two a
    exact ⟨fun a _ => h a, fun a => List.count_pos_iff.1 (by rw [h a]; decide)⟩
  · rintro ⟨h, hw⟩
    exact ⟨⟨fun _ => w, fun a => by simpa using h a (hw a)⟩, rfl⟩

/-- Link. The Gauss codes of the chord diagrams on one circle are the double occurrence words in
natural numbers. -/
theorem isCode_iff (w : List ℕ) :
    _root_.ChordDiagram.IsCode (fun _ : Fin 1 => w) ↔ IsDoubleOccurrence w := by
  simp [_root_.ChordDiagram.IsCode, IsDoubleOccurrence]

/-- Property. The length is twice the number of letters. -/
theorem length_eq {w : List α} (h : IsDoubleOccurrence w) : w.length = 2 * w.toFinset.card := by
  rw [← List.sum_toFinset_count_eq_length, Finset.sum_const_nat fun a ha =>
    h a (List.mem_toFinset.1 ha), mul_comm]

/-- Property. Each place has exactly one partner: a second place with the same letter. -/
theorem isDoubleOccurrence_iff_existsUnique (w : List α) :
    IsDoubleOccurrence w ↔ ∀ i : Fin w.length, ∃! j : Fin w.length, j ≠ i ∧ w[j] = w[i] := by
  have key (i : Fin w.length) :
      (∃! j : Fin w.length, j ≠ i ∧ w[j] = w[i]) ↔ w.count w[i] = 2 := by
    have h1 := Fin.card_filter_univ_eq_vector_get_eq_count w[i] ⟨w, rfl⟩
    have h2 : (Finset.univ.filter fun j : Fin w.length => w[j] = w[i]) =
        insert i (Finset.univ.filter fun j : Fin w.length => j ≠ i ∧ w[j] = w[i]) := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    have h3 := congrArg Finset.card h2
    rw [Finset.card_insert_of_notMem (by simp)] at h3
    rw [Fintype.existsUnique_iff_card_one]
    change _ = w.count w[i] at h1
    rw [← h1]
    change _ ↔ (Finset.univ.filter fun j : Fin w.length => w[j] = w[i]).card = 2
    omega
  simp only [key]
  exact ⟨fun h i => h _ (List.getElem_mem _), fun h a ha => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    exact h ⟨i, hi⟩⟩

/-- Property. The order of the letters does not matter. -/
theorem isDoubleOccurrence_perm {v w : List α} (h : v.Perm w) :
    IsDoubleOccurrence v ↔ IsDoubleOccurrence w := by
  simp only [IsDoubleOccurrence, h.mem_iff, h.count_eq]

/-- Property. The names of the letters do not matter. -/
theorem isDoubleOccurrence_map {β : Type*} [DecidableEq β] {f : α → β} (hf : Function.Injective f)
    (w : List α) : IsDoubleOccurrence (w.map f) ↔ IsDoubleOccurrence w := by
  simp only [IsDoubleOccurrence, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, List.count_map_of_injective _ f hf]

end Published2.ChordDiagram.DoubleOccurrenceSanity
