import Canon.WKnot.ArrowDiagram
import Canon.Lemmas.Checks.GaussDiagram.OrientedChords
import Canon.Lemmas.WKnot.Word
import Mathlib.Data.List.Permutation

/-!
# Tests for arrow diagrams on a long line

Examples and non-examples of arrow diagrams, the diagrams with at most two arrows, and the
independence of the diagram of a word of the names of its arrows. Arrow diagrams are the finite sets
of oriented chords on the line, up to the increasing bijections of the line.
-/

namespace WKnot.ArrowDiagram.Sanity

open List

/-- The diagram without arrows. -/
def empty : ArrowDiagram := ⟨[], by decide⟩

/-- The diagram with one arrow whose tail comes before its head. -/
def arrowRight : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 0], by decide⟩

/-- The diagram with one arrow whose head comes before its tail. -/
def arrowLeft : ArrowDiagram := ⟨[Sum.inr 0, Sum.inl 0], by decide⟩

/-- The diagram with two arrows whose heads both lie between the two tails, each arrow
pointing over the head of the other. -/
def wheel : ArrowDiagram := ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩

/-- A diagram with six arrows, some pointing right and some pointing left, some nested and
some crossing. -/
def sixArrows : ArrowDiagram :=
  ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inl 2, Sum.inr 0, Sum.inr 3, Sum.inl 3, Sum.inr 5,
    Sum.inr 2, Sum.inl 4, Sum.inr 4, Sum.inl 5], by decide⟩

/-- The twelve diagrams with two arrows. -/
def degreeTwo : List ArrowDiagram :=
  [⟨[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1], by decide⟩,
    ⟨[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0], by decide⟩,
    ⟨[Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1], by decide⟩,
    ⟨[Sum.inl 0, Sum.inr 1, Sum.inl 1, Sum.inr 0], by decide⟩,
    ⟨[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1], by decide⟩,
    ⟨[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1], by decide⟩,
    ⟨[Sum.inr 0, Sum.inl 0, Sum.inl 1, Sum.inr 1], by decide⟩,
    ⟨[Sum.inr 1, Sum.inl 0, Sum.inl 1, Sum.inr 0], by decide⟩,
    ⟨[Sum.inr 0, Sum.inl 0, Sum.inr 1, Sum.inl 1], by decide⟩,
    ⟨[Sum.inr 1, Sum.inl 0, Sum.inr 0, Sum.inl 1], by decide⟩,
    ⟨[Sum.inr 0, Sum.inr 1, Sum.inl 0, Sum.inl 1], by decide⟩,
    ⟨[Sum.inr 1, Sum.inr 0, Sum.inl 0, Sum.inl 1], by decide⟩]

/-! ### Examples and non-examples -/

theorem degree_empty : empty.degree = 0 := by decide

theorem degree_arrowRight : arrowRight.degree = 1 := by decide

theorem degree_wheel : wheel.degree = 2 := by decide

/-- A diagram with six arrows, as in Figure 9 of the source. -/
theorem degree_sixArrows : sixArrows.degree = 6 := by decide

/-- The two diagrams with one arrow are different: the direction of an arrow matters. -/
theorem arrowRight_ne_arrowLeft : arrowRight ≠ arrowLeft := by decide

/-- A tail alone is not an arrow: no diagram has this word. -/
theorem word_ne_tail (D : ArrowDiagram) : D.word ≠ [Sum.inl 0] := fun h =>
  absurd (h ▸ D.isArrowWord) (by decide)

/-- The head of an arrow belongs to the same arrow as its tail. -/
theorem word_ne_foreign_head (D : ArrowDiagram) : D.word ≠ [Sum.inl 0, Sum.inr 1] := fun h =>
  absurd (h ▸ D.isArrowWord) (by decide)

/-- An arrow has only one head. -/
theorem word_ne_two_heads (D : ArrowDiagram) :
    D.word ≠ [Sum.inl 0, Sum.inr 0, Sum.inr 0] := fun h =>
  absurd (h ▸ D.isArrowWord) (by decide)

/-- The arrows are numbered from `0`. -/
theorem word_ne_from_one (D : ArrowDiagram) : D.word ≠ [Sum.inl 1, Sum.inr 1] := fun h =>
  absurd (h ▸ D.isArrowWord) (by decide)

/-- The arrows are numbered in the order of their tails. -/
theorem word_ne_unordered (D : ArrowDiagram) :
    D.word ≠ [Sum.inl 1, Sum.inl 0, Sum.inr 0, Sum.inr 1] := fun h =>
  absurd (h ▸ D.isArrowWord) (by decide)

/-- A diagram is determined by its word. -/
theorem eq_of_word_eq {D D' : ArrowDiagram} (h : D.word = D'.word) : D = D' := by
  cases D; cases D'; simp only [mk.injEq]; exact h

/-! ### The diagram of a word -/

/-- The names of the arrows of a word do not matter. -/
theorem ofWord_example :
    ofWord [Sum.inl 7, Sum.inr 3, Sum.inr 7, Sum.inl 3] = wheel := by decide

/-- Every diagram is the diagram of its own word. -/
theorem ofWord_word (D : ArrowDiagram) : ofWord D.word = D := by
  refine eq_of_word_eq ?_
  have h : renumber D.word = D.word := renumber_eq_self D.isArrowWord.1 D.isArrowWord.2
  simp [ofWord, h, D.isArrowWord]

/-- The diagram of a word is defined by renumbering as soon as every arrow of the word has
exactly one tail and one head. -/
theorem word_ofWord {ι : Type*} [DecidableEq ι] {w : List (ι ⊕ ι)}
    (h : (tails w).Nodup ∧ (heads w).Perm (tails w)) : (ofWord w).word = renumber w := by
  have h' : IsArrowWord (renumber w) := renumber_isArrowWord_iff.2 h
  simp [ofWord, h']

/-- Renaming the arrows of a word injectively does not change its diagram. -/
theorem ofWord_map {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (f : ι → κ)
    (hf : Function.Injective f) (w : List (ι ⊕ ι)) :
    ofWord (w.map (Sum.map f f)) = ofWord w := by
  unfold ofWord
  simp only [renumber_map f w hf.injOn]

/-- The diagram of a valid word has as many arrows as the word has tails. -/
theorem degree_ofWord {ι : Type*} [DecidableEq ι] {w : List (ι ⊕ ι)}
    (h : (tails w).Nodup ∧ (heads w).Perm (tails w)) :
    (ofWord w).degree = (tails w).length := by
  rw [degree, word_ofWord h, tails_renumber, length_map]

/-- A word in which an arrow has no head is sent to the empty diagram. -/
theorem ofWord_tail : ofWord [(Sum.inl 0 : ℕ ⊕ ℕ)] = empty := by decide

/-! ### Properties -/

/-- The word of a diagram with `n` arrows consists of the tails and the heads of the arrows
`0, …, n - 1`, each once. -/
theorem word_perm (D : ArrowDiagram) :
    D.word ~ (List.range D.degree).map Sum.inl ++ (List.range D.degree).map Sum.inr := by
  have h := perm_tails_heads D.word
  have h1 : tails D.word = List.range D.degree := D.isArrowWord.1
  have h2 : heads D.word ~ List.range D.degree := h1 ▸ D.isArrowWord.2
  rw [h1] at h
  exact h.trans (Perm.append_left _ (h2.map _))

/-- A diagram with `n` arrows has `2 n` arrow ends. -/
theorem length_word (D : ArrowDiagram) : D.word.length = 2 * D.degree := by
  rw [(word_perm D).length_eq]
  simp only [length_append, length_map, length_range]
  omega

/-- The only diagram without arrows is the empty one. -/
theorem degree_eq_zero_iff (D : ArrowDiagram) : D.degree = 0 ↔ D = empty := by
  refine ⟨fun h => eq_of_word_eq ?_, fun h => h ▸ rfl⟩
  have := length_word D
  rw [h] at this
  exact List.eq_nil_of_length_eq_zero this

/-- There are exactly two diagrams with one arrow. -/
theorem degree_eq_one_iff (D : ArrowDiagram) :
    D.degree = 1 ↔ D = arrowRight ∨ D = arrowLeft := by
  constructor
  · intro h
    have hp := word_perm D
    rw [h] at hp
    have key : ∀ w ∈ ([Sum.inl 0, Sum.inr 0] : List (ℕ ⊕ ℕ)).permutations',
        w = [Sum.inl 0, Sum.inr 0] ∨ w = [Sum.inr 0, Sum.inl 0] := by decide
    rcases key D.word (mem_permutations'.2 hp) with h | h
    · exact Or.inl (eq_of_word_eq h)
    · exact Or.inr (eq_of_word_eq h)
  · rintro (rfl | rfl) <;> rfl

theorem length_degreeTwo : degreeTwo.length = 12 := rfl

theorem nodup_degreeTwo : degreeTwo.Nodup := by decide

/-- There are exactly twelve diagrams with two arrows. -/
theorem degree_eq_two_iff (D : ArrowDiagram) : D.degree = 2 ↔ D ∈ degreeTwo := by
  constructor
  · intro h
    have hp := word_perm D
    rw [h] at hp
    have key : ∀ w ∈ ([Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] : List (ℕ ⊕ ℕ)).permutations',
        IsArrowWord w → ofWord w ∈ degreeTwo := by decide
    have := key D.word (mem_permutations'.2 hp) D.isArrowWord
    rwa [ofWord_word] at this
  · revert D
    decide

/-! ### Chords on the skeleton -/

section Chords

open Checks.OrientedChords

/-- Finitely many oriented chords on the skeleton have one arrow diagram. -/
theorem existsUnique_diagram {C : Finset (ℝ × ℝ)} (hC : IsChordSet C) : ∃! D, IsReadOff C D :=
  existsUnique_isReadOff hC

/-- Every arrow diagram can be drawn with oriented chords on the skeleton. -/
theorem exists_chords (D : ArrowDiagram) : ∃ C, IsChordSet C ∧ IsReadOff C D :=
  exists_isReadOff D

/-- Only the order of the end points on the skeleton matters. -/
theorem diagram_eq_iff {C C' : Finset (ℝ × ℝ)} {D D' : ArrowDiagram} (h : IsReadOff C D)
    (h' : IsReadOff C' D') : D = D' ↔ ∃ X : ℝ ≃o ℝ, C.image (Prod.map X X) = C' :=
  eq_iff_exists_orderIso h h'

/-- The wheel is drawn with the chords from `0` to `2` and from `3` to `1`. -/
theorem isReadOff_wheel : IsReadOff {(0, 2), (3, 1)} wheel := by
  classical
  let f (n : ℕ) : ℝ × ℝ := (3 * n, 2 - n)
  have hf : Function.Injective f := fun m n h => by
    have := congrArg Prod.fst h
    exact_mod_cast mul_left_cancel₀ three_ne_zero this
  refine ⟨wheel.word.map (Sum.map f f), ⟨fun x => ?_, ?_⟩, (ofWord_map f hf _).trans
    (ofWord_word wheel)⟩
  · have h : (2 : ℝ) - 1 = 1 := by norm_num
    cases x <;> simp [wheel, f, arrowOf, h, or_comm]
  · norm_num [wheel, f, place]

end Chords

end WKnot.ArrowDiagram.Sanity
