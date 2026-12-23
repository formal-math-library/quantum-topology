import Canon.GaussDiagram.Formula.Witnesses.Trefoil
import Canon.WKnot.GaussDiagram
import Canon.Lemmas.ComplementaryLemmas.GaussWord
import Canon.Lemmas.WKnot.Word
import Canon.Lemmas.WKnot.Expansion
import Canon.Lemmas.WKnot.DegreeTwo
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Ring.Int.Units

/-!
# Tests for long Gauss diagrams and long w-knots

Examples and non-examples of Gauss diagrams and of the moves R1ˢ, R2, R3 and OC, and two
invariants of long w-knots. A positive kink followed by a negative kink is the trivial long
w-knot (Figure 7 of the source). The sum of the signs of the crossings shows that the first
Reidemeister move does not hold. The coefficient of the two crossed arrows in the term of
degree two of the expansion by cabling (`WKnot.expansionMap`, whose invariance is proved in
`Canon.Lemmas.WKnot.Expansion`) shows that undercrossings do not commute and that the long
trefoil is knotted. The Gauss diagrams on a long line are those on a circle with a basepoint, and a
smooth long trefoil in space gives an example.
-/

namespace WKnot.LongGaussDiagram.Sanity

open List

/-- The diagram without crossings. -/
def unknot : LongGaussDiagram := ⟨[], by decide⟩

/-- A positive kink whose over passage comes first. -/
def posKink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A positive kink whose under passage comes first. -/
def posKinkUnder : LongGaussDiagram := ⟨[Sum.inr (0, 1), Sum.inl (0, 1)], by decide⟩

/-- A negative kink whose over passage comes first. -/
def negKink : LongGaussDiagram := ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩

/-- The long trefoil: three positive crossings, met alternately over and under. -/
def trefoil : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
    Sum.inr (1, 1)], by decide⟩

/-- Two crossings of opposite signs in which one strand passes twice over another. -/
def bigon : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inr (0, 1), Sum.inr (1, -1)], by decide⟩

/-- The diagram `bigon` with a positive kink between its over and its under passages. -/
def bigonKink : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (2, 1), Sum.inr (0, 1),
    Sum.inr (1, -1)], by decide⟩

/-- One strand passes twice over another, with two positive crossings. -/
def twoOver : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inr (1, 1)], by decide⟩

/-- The same as `twoOver` with the two under passages in the other order. -/
def twoOverCrossed : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inr (0, 1)], by decide⟩

/-- Three strands crossing pairwise with positive crossings: the top strand passes over the
middle one and over the bottom one, then the middle strand passes under the top one and over
the bottom one, then the bottom strand passes under both. -/
def triangle : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1), Sum.inr (1, 1),
    Sum.inr (2, 1)], by decide⟩

/-- The diagram `triangle` after the third Reidemeister move. -/
def triangleMoved : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inl (2, 1), Sum.inr (1, 1), Sum.inr (2, 1),
    Sum.inr (0, 1)], by decide⟩

/-- The diagram `triangle` with the sign of the first crossing changed. -/
def triangleMixed : LongGaussDiagram :=
  ⟨[Sum.inl (0, -1), Sum.inl (1, 1), Sum.inr (0, -1), Sum.inl (2, 1), Sum.inr (1, 1),
    Sum.inr (2, 1)], by decide⟩

/-- What the third Reidemeister move would make of `triangleMixed`, were its signs allowed. -/
def triangleMixedMoved : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (1, -1), Sum.inr (2, 1),
    Sum.inr (0, 1)], by decide⟩

/-- Two positive crossings whose under passages are consecutive and whose over passages are
not. -/
def underPair : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (1, 1), Sum.inl (1, 1)], by decide⟩

/-- The diagram `underPair` with its two under passages exchanged. -/
def underPairSwapped : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩

/-- The diagram `triangle` with its first two over passages exchanged. -/
def triangleCrossed : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inl (2, 1), Sum.inr (0, 1),
    Sum.inr (2, 1)], by decide⟩

/-- Two crossings of opposite signs between two strands that run in opposite directions. -/
def bigonOpposite : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inr (1, -1), Sum.inr (0, 1)], by decide⟩

/-- Three strands crossing pairwise with signs `-1, -1, 1`: the top strand passes over the
bottom one and then over the middle one. -/
def triangleSigned : LongGaussDiagram :=
  ⟨[Sum.inl (0, -1), Sum.inl (1, -1), Sum.inr (1, -1), Sum.inl (2, 1), Sum.inr (0, -1),
    Sum.inr (2, 1)], by decide⟩

/-- The diagram `triangleSigned` after the third Reidemeister move. -/
def triangleSignedMoved : LongGaussDiagram :=
  ⟨[Sum.inl (0, -1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (0, -1), Sum.inr (2, 1),
    Sum.inr (1, -1)], by decide⟩

/-- The diagram `triangle` with the sign of the last crossing changed. -/
def triangleLast : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, -1), Sum.inr (1, 1),
    Sum.inr (2, -1)], by decide⟩

/-- What the third Reidemeister move would make of `triangleLast`, were its signs allowed. -/
def triangleLastMoved : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inl (2, -1), Sum.inr (1, 1), Sum.inr (2, -1),
    Sum.inr (0, 1)], by decide⟩

/-- The sum of the signs of the crossings of a diagram. -/
def signSum (G : LongGaussDiagram) : ℤ :=
  ((tails G.word).map fun a => ((a.2 : ℤˣ) : ℤ)).sum

/-! ### Gauss diagrams -/

theorem crossings_unknot : unknot.crossings = 0 := by decide

theorem crossings_trefoil : trefoil.crossings = 3 := by decide

theorem sign_trefoil : trefoil.sign 0 = 1 ∧ trefoil.sign 1 = 1 ∧ trefoil.sign 2 = 1 := by decide

theorem sign_negKink : negKink.sign 0 = -1 := by decide

/-- A crossing that the diagram does not have is given the sign `0`. -/
theorem sign_trefoil_three : trefoil.sign 3 = 0 := by decide

/-- The two kinks with the same sign are different diagrams. -/
theorem posKink_ne_posKinkUnder : posKink ≠ posKinkUnder := by decide

/-- An over passage alone is not a crossing: no diagram has this word. -/
theorem word_ne_over (G : LongGaussDiagram) : G.word ≠ [Sum.inl (0, 1)] := fun h =>
  absurd (h ▸ G.isGaussWord) (by decide)

/-- The two passages of a crossing carry the same sign. -/
theorem word_ne_two_signs (G : LongGaussDiagram) :
    G.word ≠ [Sum.inl (0, 1), Sum.inr (0, -1)] := fun h =>
  absurd (h ▸ G.isGaussWord) (by decide)

/-- A crossing has only one under passage. -/
theorem word_ne_two_under (G : LongGaussDiagram) :
    G.word ≠ [Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (0, 1)] := fun h =>
  absurd (h ▸ G.isGaussWord) (by decide)

/-- The crossings are numbered from `0`. -/
theorem word_ne_from_one (G : LongGaussDiagram) :
    G.word ≠ [Sum.inl (1, 1), Sum.inr (1, 1)] := fun h =>
  absurd (h ▸ G.isGaussWord) (by decide)

/-- The crossings are numbered in the order of their over passages. -/
theorem word_ne_unordered (G : LongGaussDiagram) :
    G.word ≠ [Sum.inl (1, 1), Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (1, 1)] := fun h =>
  absurd (h ▸ G.isGaussWord) (by decide)

/-- Every crossing has one sign: its over passage and its under passage carry the same
sign. -/
theorem sign_eq_of_mem (G : LongGaussDiagram) {i : ℕ} {s t : ℤˣ}
    (hs : Sum.inl (i, s) ∈ G.word) (ht : Sum.inr (i, t) ∈ G.word) : s = t := by
  have h1 : (i, s) ∈ tails G.word := mem_tails.2 hs
  have h2 : (i, t) ∈ tails G.word := G.isGaussWord.2.mem_iff.1 (mem_heads.2 ht)
  have hn : ((tails G.word).map Prod.fst).Nodup := by
    rw [G.isGaussWord.1]
    exact List.nodup_range
  exact (Prod.mk.inj (List.inj_on_of_nodup_map hn h1 h2 rfl)).2

/-- A diagram is determined by its word. -/
theorem eq_of_word_eq {G G' : LongGaussDiagram} (h : G.word = G'.word) : G = G' := by
  cases G; cases G'; simp only [mk.injEq]; exact h

/-- A diagram with `n` crossings has `2 n` passages through crossings. -/
theorem length_word (G : LongGaussDiagram) : G.word.length = 2 * G.crossings := by
  have h := (perm_tails_heads G.word).length_eq
  have h2 := G.isGaussWord.2.length_eq
  simp only [length_append, length_map] at h
  unfold crossings
  omega

/-- The names of the crossings of a signed word do not matter. -/
theorem ofWord_example :
    ofWord [Sum.inl (5, 1), Sum.inr (2, 1), Sum.inl (9, 1), Sum.inr (5, 1), Sum.inl (2, 1),
      Sum.inr (9, 1)] = trefoil := by decide

/-- Every diagram is the diagram of its own word. -/
theorem ofWord_word (G : LongGaussDiagram) : ofWord G.word = G := by
  refine eq_of_word_eq ?_
  have h : renumberSigned G.word = G.word :=
    renumberSigned_eq_self G.isGaussWord.1 G.isGaussWord.2
  simp [ofWord, h, G.isGaussWord]

/-- The diagram of a signed word is defined by renumbering as soon as every arrow of the word
has exactly one tail and one head. -/
theorem word_ofWord {ι : Type*} [DecidableEq ι] {w : List ((ι × ℤˣ) ⊕ (ι × ℤˣ))}
    (h : (tails w).Nodup ∧ (heads w).Perm (tails w)) : (ofWord w).word = renumberSigned w := by
  have h' : IsGaussWord (renumberSigned w) := renumberSigned_isGaussWord_iff.2 h
  simp [ofWord, h']

/-- A signed word in which a crossing has no under passage is sent to the empty diagram. -/
theorem ofWord_over : ofWord [(Sum.inl (0, 1) : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))] = unknot := by decide

/-- Making no crossing virtual changes nothing. -/
theorem erase_empty (G : LongGaussDiagram) : G.erase ∅ = G := by
  unfold erase
  simp only [Finset.notMem_empty, not_false_eq_true, decide_true, filter_true]
  exact ofWord_word G

/-- Making one crossing of the trefoil virtual leaves two crossings, renumbered. -/
theorem erase_trefoil_one :
    trefoil.erase {1} =
      ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩ := by
  decide

/-- Making all the crossings of the trefoil virtual leaves the diagram without crossings. -/
theorem erase_trefoil_all : trefoil.erase {0, 1, 2} = unknot := by decide

/-! ### The moves -/

/-- A kink may be turned over. -/
theorem r1sMove_posKink : R1sMove posKink posKinkUnder := by decide

/-- Turning a kink over twice gives it back. -/
theorem r1sMove_posKinkUnder : R1sMove posKinkUnder posKink := by decide

/-- The spun first Reidemeister move keeps the sign of the kink. -/
theorem not_r1sMove_posKink_negKink : ¬ R1sMove posKink negKink := by decide

/-- Only kinks are turned over: the two passages of a crossing of `twoOver` are not consecutive. -/
theorem not_r1sMove_twoOver (G : LongGaussDiagram) : ¬ R1sMove twoOver G :=
  have key : ∀ a ∈ tails twoOver.word, ¬ Adjacent twoOver.word (Sum.inl a) (Sum.inr a) := by decide
  fun ⟨a, ha, h, _⟩ => key a ha h

/-- Removing a kink, the first Reidemeister move, is none of the moves. -/
theorem not_wMove_posKink_unknot : ¬ WMove posKink unknot := by decide

/-- Two crossings of opposite signs between the same two strands cancel. -/
theorem r2Move_bigon : R2Move bigon unknot := by decide

/-- The second Reidemeister move in the presence of a further crossing; what is left is
renumbered. -/
theorem r2Move_bigonKink : R2Move bigonKink posKink := by decide

/-- Two crossings of the same sign between the same two strands do not cancel. -/
theorem not_r2Move_twoOver : ¬ R2Move twoOver unknot := by decide

/-- The two crossings of a second Reidemeister move are consecutive on both strands. -/
theorem not_r2Move_separated :
    ¬ R2Move ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩
      unknot := by decide

/-- Over passages that are consecutive do not make two crossings cancel: here the under passages
are kept apart by the over passage of a third crossing. -/
theorem not_r2Move_under :
    ¬ R2Move ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inr (0, 1), Sum.inl (2, 1), Sum.inr (1, -1),
      Sum.inr (2, 1)], by decide⟩ posKink := by decide

/-- Under passages that are consecutive do not make two crossings cancel. -/
theorem not_r2Move_over :
    ¬ R2Move ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inl (1, 1), Sum.inl (2, -1), Sum.inr (0, 1),
      Sum.inr (2, -1)], by decide⟩ posKinkUnder := by decide

/-- The third Reidemeister move for three positive crossings. -/
theorem r3Move_triangle : R3Move triangle triangleMoved := by decide

/-- The third Reidemeister move can be undone. -/
theorem r3Move_triangleMoved : R3Move triangleMoved triangle := by decide

/-- The signs of the three crossings of a third Reidemeister move are constrained by the
order of the passages: the positions of `triangle` do not admit the signs `-1, 1, 1`. -/
theorem not_r3Move_triangleMixed (G : LongGaussDiagram) : ¬ R3Move triangleMixed G := by
  have key : ∀ a ∈ tails triangleMixed.word, ∀ b ∈ tails triangleMixed.word,
      ∀ c ∈ tails triangleMixed.word,
      ¬ (a ≠ c ∧ Adjacent triangleMixed.word (Sum.inl a) (Sum.inl b) ∧
        Adjacent triangleMixed.word (Sum.inr a) (Sum.inl c) ∧
        Adjacent triangleMixed.word (Sum.inr b) (Sum.inr c) ∧
        a.2 * b.2 = orderSign triangleMixed.word (Sum.inr a) (Sum.inl c) *
          orderSign triangleMixed.word (Sum.inr b) (Sum.inr c) ∧
        b.2 * c.2 = orderSign triangleMixed.word (Sum.inl a) (Sum.inl b) *
          orderSign triangleMixed.word (Sum.inr a) (Sum.inl c)) := by decide
  rintro ⟨a, ha, b, hb, c, hc, h1, h2, h3, h4, h5, h6, -⟩
  exact key a ha b hb c hc ⟨h1, h2, h3, h4, h5, h6⟩

theorem not_r3Move_triangleMixed_moved : ¬ R3Move triangleMixed triangleMixedMoved := by decide

/-- Two consecutive over passages may be exchanged. -/
theorem ocMove_twoOver : OCMove twoOver twoOverCrossed := by decide

/-- Exchanging two consecutive under passages is none of the moves. -/
theorem not_wMove_underPair : ¬ WMove underPair underPairSwapped := by decide

/-- Two consecutive over passages may be exchanged also when the under passages of the two
crossings are far apart. -/
theorem ocMove_triangle : OCMove triangle triangleCrossed := by decide

/-- The second Reidemeister move between two strands that run in opposite directions. -/
theorem r2Move_bigonOpposite : R2Move bigonOpposite unknot := by decide

/-- A third Reidemeister move with crossings of both signs. -/
theorem r3Move_triangleSigned : R3Move triangleSigned triangleSignedMoved := by decide

theorem r3Move_triangleSignedMoved : R3Move triangleSignedMoved triangleSigned := by decide

/-- The second condition on the signs of a third Reidemeister move: the positions of
`triangle` do not admit the signs `1, 1, -1`, although the signs of the first two crossings
agree with the positions. -/
theorem not_r3Move_triangleLast_moved : ¬ R3Move triangleLast triangleLastMoved := by decide

/-- A third Reidemeister move in which the first two crossings have opposite signs. -/
theorem r3Move_triangleOpposite :
    R3Move
      ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (0, 1), Sum.inl (3, -1),
        Sum.inr (3, -1), Sum.inr (1, -1), Sum.inr (2, 1)], by decide⟩
      ⟨[Sum.inl (0, -1), Sum.inl (1, 1), Sum.inl (2, 1), Sum.inl (3, -1), Sum.inr (1, 1),
        Sum.inr (0, -1), Sum.inr (3, -1), Sum.inr (2, 1)], by decide⟩ := by
  decide

/-- The moves OC and R1ˢ never use the default of `ofWord`: exchanging two passages of a
diagram gives a word in which every crossing still has one over and one under passage, and
the new diagram is its renumbering. -/
theorem word_ofWord_swapLetters (G : LongGaussDiagram) {x y : (ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)}
    (hx : x ∈ G.word) (hy : y ∈ G.word) :
    (ofWord (swapLetters x y G.word)).word = renumberSigned (swapLetters x y G.word) := by
  have hv : Valid G.word := valid_of_map_fst_eq_range G.isGaussWord.1 G.isGaussWord.2
  exact word_ofWord (hv.perm (swapLetters_perm hx hy hv.nodup).symm)

/-- The move R2 never uses the default of `ofWord`. -/
theorem word_ofWord_deleteArrow (G : LongGaussDiagram) (a b : ℕ × ℤˣ) :
    (ofWord (deleteArrow b (deleteArrow a G.word))).word =
      renumberSigned (deleteArrow b (deleteArrow a G.word)) := by
  have hv : Valid G.word := valid_of_map_fst_eq_range G.isGaussWord.1 G.isGaussWord.2
  have h1 : Valid (deleteArrow a G.word) := by
    have := hv.filter fun x => decide (x ≠ a)
    simpa [deleteArrow] using this
  have h2 : Valid (deleteArrow b (deleteArrow a G.word)) := by
    have := h1.filter fun x => decide (x ≠ b)
    simpa [deleteArrow] using this
  exact word_ofWord h2

/-- The move R3 never uses the default of `ofWord`. -/
theorem word_ofWord_triangleSwap (G : LongGaussDiagram) {a b c : ℕ × ℤˣ}
    (ha : a ∈ tails G.word) (hb : b ∈ tails G.word) (hc : c ∈ tails G.word) :
    (ofWord (triangleSwap a b c G.word)).word = renumberSigned (triangleSwap a b c G.word) := by
  have hv : Valid G.word := valid_of_map_fst_eq_range G.isGaussWord.1 G.isGaussWord.2
  have p1 := swapLetters_perm (hv.inr_mem_iff.2 (mem_tails.1 hb))
    (hv.inr_mem_iff.2 (mem_tails.1 hc)) hv.nodup
  have v1 := hv.perm p1.symm
  have p2 := swapLetters_perm (x := Sum.inr a) (y := Sum.inl c)
    (p1.mem_iff.2 (hv.inr_mem_iff.2 (mem_tails.1 ha))) (p1.mem_iff.2 (mem_tails.1 hc)) v1.nodup
  have v2 := v1.perm p2.symm
  have p3 := swapLetters_perm (x := Sum.inl a) (y := Sum.inl b)
    (p2.mem_iff.2 (p1.mem_iff.2 (mem_tails.1 ha))) (p2.mem_iff.2 (p1.mem_iff.2 (mem_tails.1 hb)))
    v2.nodup
  exact word_ofWord (v2.perm p3.symm)

/-- The moves R1ˢ, R2, R3 and OC are all imposed on long w-knots; without OC one would have long
v-knots. -/
theorem wMove_examples : WMove posKink posKinkUnder ∧ WMove bigon unknot ∧
    WMove triangle triangleMoved ∧ WMove twoOver twoOverCrossed := by decide

/-! ### Long w-knots -/

/-- Diagrams related by a move give the same long w-knot. -/
theorem mk_eq_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') :
    LongWKnot.mk G = LongWKnot.mk G' :=
  Quot.sound h

/-- Every long w-knot has a diagram. -/
theorem exists_mk_eq (K : LongWKnot) : ∃ G, LongWKnot.mk G = K :=
  Quot.exists_rep K

theorem mk_posKink : LongWKnot.mk posKink = LongWKnot.mk posKinkUnder :=
  mk_eq_of_wMove (Or.inl r1sMove_posKink)

theorem mk_bigon : LongWKnot.mk bigon = LongWKnot.mk unknot :=
  mk_eq_of_wMove (Or.inr (Or.inl r2Move_bigon))

theorem mk_triangle : LongWKnot.mk triangle = LongWKnot.mk triangleMoved :=
  mk_eq_of_wMove (Or.inr (Or.inr (Or.inl r3Move_triangle)))

theorem mk_twoOver : LongWKnot.mk twoOver = LongWKnot.mk twoOverCrossed :=
  mk_eq_of_wMove (Or.inr (Or.inr (Or.inr ocMove_twoOver)))

/-- A positive kink followed by a negative kink is the trivial long w-knot, as in Figure 7 of
the source: the negative over-then-under kink is the inverse of the positive one for
concatenation. No single move removes the two kinks (`not_r2Move_separated`): a second
Reidemeister move creates two crossings, a third Reidemeister move follows, and two second
Reidemeister moves remove the four crossings. -/
theorem mk_posKink_negKink :
    LongWKnot.mk ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ =
      LongWKnot.mk unknot := by
  have h1 : R2Move
      ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (0, 1), Sum.inl (3, -1),
        Sum.inr (3, -1), Sum.inr (1, -1), Sum.inr (2, 1)], by decide⟩
      ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ := by
    decide
  have h2 : R3Move
      ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (0, 1), Sum.inl (3, -1),
        Sum.inr (3, -1), Sum.inr (1, -1), Sum.inr (2, 1)], by decide⟩
      ⟨[Sum.inl (0, -1), Sum.inl (1, 1), Sum.inl (2, 1), Sum.inl (3, -1), Sum.inr (1, 1),
        Sum.inr (0, -1), Sum.inr (3, -1), Sum.inr (2, 1)], by decide⟩ := by
    decide
  have h3 : R2Move
      ⟨[Sum.inl (0, -1), Sum.inl (1, 1), Sum.inl (2, 1), Sum.inl (3, -1), Sum.inr (1, 1),
        Sum.inr (0, -1), Sum.inr (3, -1), Sum.inr (2, 1)], by decide⟩
      ⟨[Sum.inl (0, -1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inr (0, -1)], by decide⟩ := by
    decide
  have h4 : R2Move
      ⟨[Sum.inl (0, -1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inr (0, -1)], by decide⟩ unknot := by
    decide
  exact (mk_eq_of_wMove (Or.inr (Or.inl h1))).symm.trans
    ((mk_eq_of_wMove (Or.inr (Or.inr (Or.inl h2)))).trans
      ((mk_eq_of_wMove (Or.inr (Or.inl h3))).trans (mk_eq_of_wMove (Or.inr (Or.inl h4)))))

/-- The other pair of kinks of Figure 7 of the source: a positive under-then-over kink
followed by a negative one is the trivial long w-knot. The two kinks are turned over by the
spun first Reidemeister move. -/
theorem mk_posKinkUnder_negKinkUnder :
    LongWKnot.mk ⟨[Sum.inr (0, 1), Sum.inl (0, 1), Sum.inr (1, -1), Sum.inl (1, -1)], by decide⟩ =
      LongWKnot.mk unknot := by
  have h1 : R1sMove
      ⟨[Sum.inr (0, 1), Sum.inl (0, 1), Sum.inr (1, -1), Sum.inl (1, -1)], by decide⟩
      ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (1, -1), Sum.inl (1, -1)], by decide⟩ := by
    decide
  have h2 : R1sMove
      ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (1, -1), Sum.inl (1, -1)], by decide⟩
      ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩ := by
    decide
  exact (mk_eq_of_wMove (Or.inl h1)).trans
    ((mk_eq_of_wMove (Or.inl h2)).trans mk_posKink_negKink)

theorem signSum_ofWord {w : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ))}
    (h : (tails w).Nodup ∧ (heads w).Perm (tails w)) :
    signSum (ofWord w) = ((tails w).map fun a => ((a.2 : ℤˣ) : ℤ)).sum := by
  rw [signSum, word_ofWord h, tails_renumberSigned, map_map]
  rfl

theorem sum_map_filter_ne {α : Type*} [DecidableEq α] (f : α → ℤ) {l : List α} (hl : l.Nodup)
    {a : α} (ha : a ∈ l) :
    ((l.filter fun x => decide (x ≠ a)).map f).sum = (l.map f).sum - f a := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    rw [nodup_cons] at hl
    by_cases hx : x = a
    · subst hx
      have : (l.filter fun y => decide (y ≠ x)) = l :=
        filter_eq_self.2 fun y hy => by
          have hyx : y ≠ x := fun e => hl.1 (e ▸ hy)
          simpa using hyx
      rw [filter_cons, if_neg (by simp), this, map_cons, sum_cons]
      omega
    · have ha' : a ∈ l := (mem_cons.1 ha).resolve_left fun e => hx e.symm
      simp only [filter_cons, ne_eq, hx, not_false_eq_true, decide_true, if_true, map_cons,
        sum_cons, ih hl.2 ha']
      omega

/-- The sum of the signs of the crossings is unchanged by every move. -/
theorem signSum_eq_of_wMove {G G' : LongGaussDiagram} (h : WMove G G') :
    signSum G = signSum G' := by
  have hv : Valid G.word := valid_of_map_fst_eq_range G.isGaussWord.1 G.isGaussWord.2
  have perm_case : ∀ w' : List ((ℕ × ℤˣ) ⊕ (ℕ × ℤˣ)), w' ~ G.word →
      signSum G = signSum (ofWord w') := fun w' hp => by
    rw [signSum_ofWord (hv.perm hp.symm), signSum]
    exact ((Perm.tails hp).map _).sum_eq.symm
  rcases h with ⟨a, ha, -, rfl⟩ | ⟨a, ha, b, hb, hab, -, -, rfl⟩ |
    ⟨a, ha, b, hb, c, hc, -, -, -, -, -, -, rfl⟩ | ⟨a, ha, b, hb, -, rfl⟩
  · exact perm_case _ (swapLetters_perm (mem_tails.1 ha)
      (hv.inr_mem_iff.2 (mem_tails.1 ha)) hv.nodup)
  · rw [signSum_ofWord ((hv.deleteArrow a).deleteArrow b), signSum, tails_deleteArrow,
      tails_deleteArrow]
    have hab' : ((b.2 : ℤˣ) : ℤ) = -((a.2 : ℤˣ) : ℤ) := by rw [hab]; simp
    have hne : b ≠ a := by
      rintro rfl
      rcases Int.units_eq_one_or b.2 with h | h <;> rw [h] at hab' <;> simp at hab'
    have hb' : b ∈ (tails G.word).filter fun x => decide (x ≠ a) :=
      mem_filter.2 ⟨hb, by simpa using hne⟩
    rw [sum_map_filter_ne _ (hv.1.filter _) hb', sum_map_filter_ne _ hv.1 ha]
    omega
  · exact perm_case _ (triangleSwap_perm hv ha hb hc)
  · exact perm_case _ (swapLetters_perm (mem_tails.1 ha) (mem_tails.1 hb) hv.nodup)

/-- A kink cannot be removed: the first Reidemeister move does not hold for long w-knots. -/
theorem mk_posKink_ne_mk_unknot : LongWKnot.mk posKink ≠ LongWKnot.mk unknot := by
  intro h
  have : signSum posKink = signSum unknot :=
    congrArg (Quot.lift signSum fun _ _ => signSum_eq_of_wMove) h
  revert this
  decide

/-- A positive kink and a negative kink are different long w-knots. -/
theorem mk_posKink_ne_mk_negKink : LongWKnot.mk posKink ≠ LongWKnot.mk negKink := by
  intro h
  have : signSum posKink = signSum negKink :=
    congrArg (Quot.lift signSum fun _ _ => signSum_eq_of_wMove) h
  revert this
  decide

/-! ### Undercrossings do not commute, and the trefoil is knotted -/

/-- The coefficient of the diagram with two crossed arrows in the term of degree two of the
expansion of a diagram by cabling. -/
noncomputable def crossCount (G : LongGaussDiagram) : ℚ :=
  ArrowSpace.crossCoeff (expansionTerm 2 G.word)

/-- The coefficient `crossCount` is an invariant of long w-knots. -/
theorem crossCount_eq_of_mk_eq {G G' : LongGaussDiagram}
    (h : LongWKnot.mk G = LongWKnot.mk G') : crossCount G = crossCount G' := by
  rw [crossCount, crossCount, ← expansionMap_single_mk, ← expansionMap_single_mk, h]

theorem crossCoeff_ofWord {ι : Type*} [DecidableEq ι] (w : List (ι ⊕ ι)) :
    ArrowSpace.crossCoeff (ArrowSpace.ofWord w) =
      if ArrowDiagram.ofWord w = crossed then 1 else 0 :=
  ArrowSpace.crossCoeff_of _

theorem crossCount_unknot : crossCount unknot = 0 := by
  have hS : (tails unknot.word).toFinset = ∅ := by decide
  rw [crossCount, expansionTerm, hS, expSum_empty, if_neg (by decide), map_zero]

/-- Two kinks side by side: no pair of crossed arrows. -/
theorem crossCount_underPair : crossCount underPair = 0 := by
  have hS : (tails underPair.word).toFinset = {(0, 1), (1, 1)} := by decide
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [crossCount, expansionTerm, hS, expSum_pair (by decide), ha, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [map_add, map_smul, crossCoeff_ofWord]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide)]
  simp

theorem crossCount_underPairSwapped : crossCount underPairSwapped = 1 := by
  have hS : (tails underPairSwapped.word).toFinset = {(0, 1), (1, 1)} := by decide
  have ha : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [crossCount, expansionTerm, hS, expSum_pair (by decide), ha, Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [map_add, map_smul, crossCoeff_ofWord]
  rw [if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  simp [sgn]

/-- Among the pairs of crossings of the trefoil exactly one gives two crossed arrows. -/
theorem crossCount_trefoil : crossCount trefoil = 1 := by
  have hS : (tails trefoil.word).toFinset = {(0, 1), (1, 1), (2, 1)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [crossCount, expansionTerm, hS, expSum_triple (by decide) (by decide) (by decide), h2,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h2, h1, h0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  simp only [map_add, map_smul, crossCoeff_ofWord]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
    if_neg (by decide), if_neg (by decide)]
  simp [sgn]

/-- Undercrossings do not commute: exchanging the two consecutive under passages of
`underPair` gives another long w-knot. -/
theorem mk_underPair_ne_mk_underPairSwapped :
    LongWKnot.mk underPair ≠ LongWKnot.mk underPairSwapped := by
  intro h
  have := crossCount_eq_of_mk_eq h
  rw [crossCount_underPair, crossCount_underPairSwapped] at this
  exact zero_ne_one this

/-- The long trefoil is knotted as a long w-knot. -/
theorem mk_trefoil_ne_mk_unknot : LongWKnot.mk trefoil ≠ LongWKnot.mk unknot := by
  intro h
  have := crossCount_eq_of_mk_eq h
  rw [crossCount_trefoil, crossCount_unknot] at this
  exact one_ne_zero this

/-! ### Knots in space -/

open ComplementaryLemmas.GaussWord

/-- A circle with a basepoint, cut open there, is a long line: the Gauss diagrams on a long line are
those on a circle with a basepoint. -/
theorem cutOpen_bijective : Function.Bijective cutOpen :=
  bijective_cutOpen

/-- Three positive crossings, met alternately under and over. -/
def trefoilUnder : LongGaussDiagram :=
  ⟨[Sum.inr (1, 1), Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1),
    Sum.inl (2, 1)], by decide⟩

/-- This is the Gauss diagram of a smooth long knot in space. -/
theorem exists_longKnot : ∃ (K : Knot.LongKnot) (D : BasedGaussDiagram),
    K.HasGaussDiagram D ∧ cutOpen D = trefoilUnder :=
  ⟨_, _, Knot.LongKnot.Trefoil.hasGaussDiagram_knot, by decide⟩

theorem crossCount_trefoilUnder : crossCount trefoilUnder = 1 := by
  have hS : (tails trefoilUnder.word).toFinset = {(0, 1), (1, 1), (2, 1)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [crossCount, expansionTerm, hS, expSum_triple (by decide) (by decide) (by decide), h2,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h2, h1, h0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  simp only [map_add, map_smul, crossCoeff_ofWord]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide),
    if_neg (by decide), if_neg (by decide)]
  simp [sgn]

/-- This long knot is knotted as a long w-knot. -/
theorem mk_trefoilUnder_ne_mk_unknot : LongWKnot.mk trefoilUnder ≠ LongWKnot.mk unknot := fun h =>
  one_ne_zero (crossCount_trefoilUnder.symm.trans
    ((crossCount_eq_of_mk_eq h).trans crossCount_unknot))

end WKnot.LongGaussDiagram.Sanity
