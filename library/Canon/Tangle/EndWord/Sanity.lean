/-
Tests of `TangleB.topWord` and `TangleB.botWord`: the words of vertical strands run in either
direction, of parallel strands with any word, of two strands that cross, of half circles
standing on the bottom line or hanging from the top line, and of a circle; the description of
each word by the end points of its face listed from left to right, with the direction of the
velocity there; the number of letters; the change of all signs when all arcs are reversed; the
words of products and of tensor products; invariance under orientation-preserving changes of
parametrisation and under isotopy with free ends; dependence on the end points only.
-/
import Canon.Tangle.EndWord
import Canon.Tangle.Reparam
import Canon.Lemmas.Tangle.WordExamples
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.ReverseArcs

namespace TangleB.EndWordSanity

open Set

variable {a c : ℕ}

/-! ### Values -/

/-- A vertical strand run from the top to the bottom has the word `+` on both lines. -/
theorem words_strand_down :
    ∃ T : TangleB 1 0, T.width = 2 ∧ T.height = 1 ∧
      (∀ t, T.arc 0 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧ T.topWord = [true] ∧ T.botWord = [true] :=
  ⟨segment 2 1 1 true one_pos one_pos one_lt_two, rfl, rfl,
    fun t => by simp [segment, Curve.strand], faceWord_segment true, faceWord_segment false⟩

/-- A vertical strand run from the bottom to the top has the word `-` on both lines. -/
theorem words_strand_up :
    ∃ T : TangleB 1 0, T.width = 2 ∧ T.height = 1 ∧
      (∀ t, T.arc 0 t = ((1 : ℝ), (0 : ℝ), t)) ∧ T.topWord = [false] ∧ T.botWord = [false] :=
  ⟨segment 2 1 1 false one_pos one_pos one_lt_two, rfl, rfl,
    fun t => by simp [segment, Curve.strand], faceWord_segment true, faceWord_segment false⟩

/-- Two vertical strands, the first at `x = 2` run downwards and the second at `x = 1` run
upwards: each word reads the strand on the left first, whatever the numbering of the arcs. -/
theorem words_two_strands :
    ∃ T : TangleB 2 0, T.width = 3 ∧ T.height = 1 ∧
      (∀ t, T.arc 0 t = ((2 : ℝ), (0 : ℝ), 1 - t)) ∧ (∀ t, T.arc 1 t = ((1 : ℝ), (0 : ℝ), t)) ∧
      T.topWord = [false, true] ∧ T.botWord = [false, true] := by
  have hp : Function.Injective ![(2 : ℝ), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpw : ∀ i, ![(2 : ℝ), 1] i ∈ Ioo (0 : ℝ) 3 := by
    intro i
    fin_cases i <;> constructor <;> norm_num
  have hσ : StrictMono (![(2 : ℝ), 1] ∘ Equiv.swap (0 : Fin 2) 1) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hword : ∀ top, (signedStrands 3 1 (by norm_num) one_pos ![(2 : ℝ), 1] ![true, false]
      hp hpw).faceWord top = [false, true] := fun top => by
    rw [faceWord_signedStrands top (Equiv.swap (0 : Fin 2) 1) hσ]
    simp [List.ofFn_succ]
  exact ⟨signedStrands 3 1 (by norm_num) one_pos ![(2 : ℝ), 1] ![true, false] hp hpw, rfl, rfl,
    fun t => by simp [signedStrands, Curve.strand], fun t => by simp [signedStrands, Curve.strand],
    hword true, hword false⟩

/-- Parallel vertical strands with prescribed directions: for every word `w`, the strands over
`x = 1/2, 3/2, …`, of which the `i`-th is run downwards when the `i`-th letter of `w` is `+` and
upwards when it is `-`, have the word `w` on both lines. -/
theorem words_strands (w : List Bool) :
    ∃ T : TangleB w.length 0, T.height = 1 ∧
      (∀ (i : Fin w.length) (t : ℝ),
        T.arc i t = ((1 / 2 + (i : ℕ) : ℝ), (0 : ℝ), if w.get i then 1 - t else t)) ∧
      T.topWord = w ∧ T.botWord = w :=
  ⟨strands w, rfl, strands_arc w, strands_topWord w, strands_botWord w⟩

/-- Two strands that exchange the positions `x = 1/2` and `x = 3/2`, both run downwards: a
crossing of two downward strands has the word `++` on both lines. -/
theorem words_crossing :
    ∃ T : TangleB 2 0, T.width = 2 ∧ T.height = 1 ∧
      T.arc 0 0 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∧ T.arc 0 1 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      T.arc 1 0 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∧ T.arc 1 1 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      T.topWord = [true, true] ∧ T.botWord = [true, true] :=
  ⟨crossing true false false, rfl, rfl,
    by simpa [endPoint] using crossing_endPoint_zero true false false false,
    by simpa [endPoint] using crossing_endPoint_zero true false false true,
    by simpa [endPoint] using crossing_endPoint_one true false false false,
    by simpa [endPoint] using crossing_endPoint_one true false false true,
    crossing_topWord true false false, crossing_botWord true false false⟩

/-- Two strands that exchange their positions, the first run upwards from the lower left to the
upper right and the second run downwards from the upper left to the lower right: each strand
carries the same letter at its two ends, `-` for the first and `+` for the second. -/
theorem words_crossing_mixed :
    ∃ T : TangleB 2 0, T.width = 2 ∧ T.height = 1 ∧
      T.arc 0 0 = ((1 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∧ T.arc 0 1 = ((3 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∧
      T.arc 1 0 = ((1 / 2 : ℝ), (0 : ℝ), (1 : ℝ)) ∧ T.arc 1 1 = ((3 / 2 : ℝ), (0 : ℝ), (0 : ℝ)) ∧
      T.topWord = [true, false] ∧ T.botWord = [false, true] :=
  ⟨crossing true true false, rfl, rfl,
    by simpa [endPoint] using crossing_endPoint_zero true true false false,
    by simpa [endPoint] using crossing_endPoint_zero true true false true,
    by simpa [endPoint] using crossing_endPoint_one true true false false,
    by simpa [endPoint] using crossing_endPoint_one true true false true,
    crossing_topWord true true false, crossing_botWord true true false⟩

/-- The upper half of the unit circle about `(2, 0, 0)`, run from left to right: no end on the
top line; on the bottom line it leaves upwards on the left and arrives downwards on the right. -/
theorem words_cap :
    ∃ T : TangleB 1 0, T.width = 4 ∧ T.height = 2 ∧
      (∀ t, T.arc 0 t = (2 - Real.cos (Real.pi * t), (0 : ℝ), Real.sin (Real.pi * t))) ∧
      T.topWord = [] ∧ T.botWord = [false, true] :=
  ⟨halfCircleCap 4 2 2 1 true one_pos one_lt_two (by norm_num) one_lt_two, rfl, rfl,
    fun t => by simp [halfCircleCap, Curve.arch, signedRadius], topWord_halfCircleCap,
    botWord_halfCircleCap⟩

/-- The same half circle run from right to left has the opposite bottom word. -/
theorem words_cap_reversed :
    ∃ T : TangleB 1 0, T.width = 4 ∧ T.height = 2 ∧
      (∀ t, T.arc 0 t = (2 + Real.cos (Real.pi * t), (0 : ℝ), Real.sin (Real.pi * t))) ∧
      T.topWord = [] ∧ T.botWord = [true, false] :=
  ⟨halfCircleCap 4 2 2 1 false one_pos one_lt_two (by norm_num) one_lt_two, rfl, rfl,
    fun t => by simp [halfCircleCap, Curve.arch, signedRadius], topWord_halfCircleCap,
    botWord_halfCircleCap⟩

/-- The lower half of the unit circle about `(2, 0, 2)`, hanging from the top line and run from
left to right: it leaves downwards on the left and arrives upwards on the right, and has no end
on the bottom line. -/
theorem words_cup :
    ∃ T : TangleB 1 0, T.width = 4 ∧ T.height = 2 ∧
      (∀ t, T.arc 0 t = (2 - Real.cos (Real.pi * t), (0 : ℝ), 2 - Real.sin (Real.pi * t))) ∧
      T.topWord = [true, false] ∧ T.botWord = [] :=
  ⟨halfCircleCup 4 2 2 1 true one_pos one_lt_two (by norm_num) one_lt_two, rfl, rfl,
    fun t => by simp [halfCircleCup, Curve.arch, signedRadius, sub_eq_add_neg],
    topWord_halfCircleCup, botWord_halfCircleCup⟩

/-- The same hanging half circle run from right to left has the opposite top word. -/
theorem words_cup_reversed :
    ∃ T : TangleB 1 0, T.width = 4 ∧ T.height = 2 ∧
      (∀ t, T.arc 0 t = (2 + Real.cos (Real.pi * t), (0 : ℝ), 2 - Real.sin (Real.pi * t))) ∧
      T.topWord = [false, true] ∧ T.botWord = [] :=
  ⟨halfCircleCup 4 2 2 1 false one_pos one_lt_two (by norm_num) one_lt_two, rfl, rfl,
    fun t => by simp [halfCircleCup, Curve.arch, signedRadius, sub_eq_add_neg],
    topWord_halfCircleCup, botWord_halfCircleCup⟩

/-- A round circle inside the box, a tangle without end points, has empty words. -/
theorem words_circle :
    ∃ T : TangleB 0 1, T.width = 4 ∧ T.height = 4 ∧
      (∀ t, T.circle 0 t =
        (2 + Real.cos (2 * Real.pi * t), (0 : ℝ), 2 + Real.sin (2 * Real.pi * t))) ∧
      T.topWord = [] ∧ T.botWord = [] :=
  ⟨roundCircle 4 4 2 2 1 one_pos one_lt_two (by norm_num) one_lt_two (by norm_num), rfl, rfl,
    fun t => by simp [roundCircle, Curve.circle], faceWord_of_no_arcs _ true,
    faceWord_of_no_arcs _ false⟩

/-! ### Properties -/

/-- Closed components carry no letters: a tangle without arcs has empty words. -/
theorem words_of_no_arcs (T : TangleB 0 c) : T.topWord = [] ∧ T.botWord = [] :=
  ⟨faceWord_of_no_arcs T true, faceWord_of_no_arcs T false⟩

/-- Every arc contributes two letters: the two words of a tangle with `a` arcs have `2 * a`
letters altogether. -/
theorem length_words (T : TangleB a c) : T.topWord.length + T.botWord.length = 2 * a :=
  length_topWord_add_length_botWord T

/-- The top word, described without sorting: the ends on the top face `z = height` can be listed
by strictly increasing `x`-coordinate, and the word then has the letter `+` for each initial
point of an arc in the list, where the velocity of the arc does not point upwards, and `-` for
each final point, where the velocity does not point downwards. -/
theorem topWord_spec (T : TangleB a c) :
    ∃ l : List (Fin a × Bool),
      (∀ e, e ∈ l ↔ (T.arc e.1 (if e.2 then 1 else 0)).2.2 = T.height) ∧
      l.Pairwise (fun e e' =>
        (T.arc e.1 (if e.2 then 1 else 0)).1 < (T.arc e'.1 (if e'.2 then 1 else 0)).1) ∧
      (T.topWord = l.map fun e => !e.2) ∧
      ∀ e ∈ l, if e.2 then 0 ≤ (deriv (T.arc e.1) 1).2.2 else (deriv (T.arc e.1) 0).2.2 ≤ 0 := by
  classical
  obtain ⟨l, hmem, hs⟩ := T.exists_list_faceWord true
  have hmem' : ∀ e, e ∈ l ↔ (T.arc e.1 (if e.2 then 1 else 0)).2.2 = T.height :=
    fun e => by simpa [IsTopEnd, endPoint] using hmem e
  refine ⟨l, hmem', hs, ?_, ?_⟩
  · rw [topWord, T.faceWord_eq_map true hmem hs]
    refine List.map_congr_left fun e he => ?_
    have htop : T.IsTopEnd e := by simpa using (hmem e).1 he
    simp [endSign, htop]
  · rintro ⟨i, b⟩ he
    have hz := (hmem' _).1 he
    cases b
    · simpa using (T.deriv_arc_snd_snd_of_top i).1 (by simpa using hz)
    · simpa using (T.deriv_arc_snd_snd_of_top i).2 (by simpa using hz)

/-- The bottom word, described without sorting: the ends on the bottom face `z = 0` can be
listed by strictly increasing `x`-coordinate, and the word then has the letter `+` for each
final point of an arc in the list, where the velocity of the arc does not point upwards, and
`-` for each initial point, where the velocity does not point downwards. -/
theorem botWord_spec (T : TangleB a c) :
    ∃ l : List (Fin a × Bool),
      (∀ e, e ∈ l ↔ (T.arc e.1 (if e.2 then 1 else 0)).2.2 = 0) ∧
      l.Pairwise (fun e e' =>
        (T.arc e.1 (if e.2 then 1 else 0)).1 < (T.arc e'.1 (if e'.2 then 1 else 0)).1) ∧
      (T.botWord = l.map fun e => e.2) ∧
      ∀ e ∈ l, if e.2 then (deriv (T.arc e.1) 1).2.2 ≤ 0 else 0 ≤ (deriv (T.arc e.1) 0).2.2 := by
  classical
  obtain ⟨l, hmem, hs⟩ := T.exists_list_faceWord false
  have hmem' : ∀ e, e ∈ l ↔ ¬ T.IsTopEnd e := fun e => by simpa using hmem e
  have hmem'' : ∀ e, e ∈ l ↔ (T.arc e.1 (if e.2 then 1 else 0)).2.2 = 0 :=
    fun e => (hmem' e).trans (T.not_isTopEnd_iff e)
  refine ⟨l, hmem'', hs, ?_, ?_⟩
  · rw [botWord, T.faceWord_eq_map false hmem hs]
    refine List.map_congr_left fun e he => ?_
    simp [endSign, (hmem' e).1 he]
  · rintro ⟨i, b⟩ he
    have hz := (hmem'' _).1 he
    cases b
    · simpa using (T.deriv_arc_snd_snd_of_bot i).1 (by simpa using hz)
    · simpa using (T.deriv_arc_snd_snd_of_bot i).2 (by simpa using hz)

/-- Reversing the orientation of all the arcs changes all the signs: the tangle with every arc
run backwards exists, and its words are those of the given tangle with `+` and `-` exchanged. -/
theorem words_reversed (T : TangleB a c) :
    (∃ T' : TangleB a c, ∀ i t, T'.arc i t = T.arc i (1 - t)) ∧
      ∀ T' : TangleB a c, (∀ i t, T'.arc i t = T.arc i (1 - t)) →
        T'.topWord = T.topWord.map (!·) ∧ T'.botWord = T.botWord.map (!·) := by
  refine ⟨⟨T.reverseArcs fun _ => true, fun i t => by simp [reverseArcs_arc]⟩, fun T' h => ?_⟩
  have h' : ∀ i, T'.arc i 0 = T.arc i 1 ∧ T'.arc i 1 = T.arc i 0 :=
    fun i => ⟨by rw [h, sub_zero], by rw [h, sub_self]⟩
  exact ⟨faceWord_of_reversed h' true, faceWord_of_reversed h' false⟩

/-- Stacking: if `T` is a product of `T₁`, on top, and `T₂`, then the word on the bottom line of
`T₁` is the word on the top line of `T₂`, and `T` has the top word of `T₁` and the bottom word
of `T₂`. -/
theorem words_of_isProduct {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (T : TangleB a c) (h : IsProduct T₁ T₂ T) :
    T₁.botWord = T₂.topWord ∧ T.topWord = T₁.topWord ∧ T.botWord = T₂.botWord :=
  ⟨h.botWord_eq_topWord, h.topWord_eq, h.botWord_eq⟩

/-- Juxtaposition: if `T` is a tensor product of `T₁`, on the left, and `T₂`, then each word of
`T` is the word of `T₁` followed by the word of `T₂`. -/
theorem words_of_isTensor {a₁ c₁ a₂ c₂ : ℕ} (T₁ : TangleB a₁ c₁) (T₂ : TangleB a₂ c₂)
    (T : TangleB a c) (h : IsTensor T₁ T₂ T) :
    T.topWord = T₁.topWord ++ T₂.topWord ∧ T.botWord = T₁.botWord ++ T₂.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-- The words belong to the oriented tangle: they do not change under an orientation-preserving
change of parametrisation. -/
theorem words_eq_of_isReparam (T T' : TangleB a c) (h : T.IsReparam T') :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-- The words are invariants of isotopy with free ends. -/
theorem words_eq_of_freeEndIsotopic (T T' : TangleB a c) (h : T.FreeEndIsotopic T') :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-- The words only depend on the height of the box and on the end points of the arcs: two tangles
of the same height whose arcs have the same initial and final points have the same words, whatever
the other values of their components are. -/
theorem words_eq_of_ends_eq (T T' : TangleB a c) (hh : T.height = T'.height)
    (h0 : ∀ i, T'.arc i 0 = T.arc i 0) (h1 : ∀ i, T'.arc i 1 = T.arc i 1) :
    T.topWord = T'.topWord ∧ T.botWord = T'.botWord := by
  have h : T.EndsMatch T' (Equiv.refl _) := by
    refine endsMatch_of_endPoint_eq hh fun e => ?_
    rcases e with ⟨i, b⟩
    cases b
    · exact h0 i
    · exact h1 i
  exact ⟨h.topWord_eq, h.botWord_eq⟩

end TangleB.EndWordSanity
