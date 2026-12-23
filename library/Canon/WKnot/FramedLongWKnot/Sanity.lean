import Canon.WKnot.FramedLongWKnot
import Canon.WKnot.Expansion
import Canon.WKnot.GaussDiagram.Sanity

/-!
# Tests for long v-knots and framed long w-knots

Examples of diagrams that the moves identify, first as long v-knots and then as framed long
w-knots, and diagrams that stay apart: a kink cannot be removed, a positive kink is not a
negative one, undercrossings do not commute and the long trefoil is knotted. The classes of
long v-knots under OC are compared with `WKnot.LongWKnot`, the classes of Gauss diagrams under
the four moves taken together: the two are in bijection, compatibly with the diagrams.
-/

namespace FramedLongWKnotSanity

open WKnot

/-- The diagram without crossings. -/
def unknot : LongGaussDiagram := ⟨[], by decide⟩

/-- A positive kink whose over passage comes first. -/
def posKink : LongGaussDiagram := ⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩

/-- A positive kink whose under passage comes first. -/
def posKinkUnder : LongGaussDiagram := ⟨[Sum.inr (0, 1), Sum.inl (0, 1)], by decide⟩

/-- A negative kink whose over passage comes first. -/
def negKink : LongGaussDiagram := ⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩

/-- A positive kink followed by a negative kink. -/
def kinkPair : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, -1), Sum.inr (1, -1)], by decide⟩

/-- One strand passes twice over another, with crossings of opposite signs. -/
def bigon : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inr (0, 1), Sum.inr (1, -1)], by decide⟩

/-- Three strands crossing pairwise with positive crossings, before the third Reidemeister
move. -/
def triangle : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1), Sum.inr (1, 1),
    Sum.inr (2, 1)], by decide⟩

/-- The diagram `triangle` after the third Reidemeister move. -/
def triangleMoved : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inl (2, 1), Sum.inr (1, 1), Sum.inr (2, 1),
    Sum.inr (0, 1)], by decide⟩

/-- One strand passes twice over another, with two positive crossings. -/
def twoOver : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inr (1, 1)], by decide⟩

/-- The diagram `twoOver` with its two over passages exchanged. -/
def twoOverCrossed : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inr (0, 1)], by decide⟩

/-- Two positive crossings whose under passages are consecutive and whose over passages are
not. -/
def underPair : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inr (1, 1), Sum.inl (1, 1)], by decide⟩

/-- The diagram `underPair` with its two under passages exchanged. -/
def underPairSwapped : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (1, 1), Sum.inr (0, 1), Sum.inl (1, 1)], by decide⟩

/-- The long trefoil: three positive crossings, met alternately over and under. -/
def trefoil : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (2, 1), Sum.inl (1, 1), Sum.inr (0, 1), Sum.inl (2, 1),
    Sum.inr (1, 1)], by decide⟩

/-- Three positive kinks in a row. -/
def threeKinks : LongGaussDiagram :=
  ⟨[Sum.inl (0, 1), Sum.inr (0, 1), Sum.inl (1, 1), Sum.inr (1, 1), Sum.inl (2, 1),
    Sum.inr (2, 1)], by decide⟩

/-! ### Long v-knots -/

/-- Diagrams related by a spun first Reidemeister move give the same long v-knot. -/
theorem longVKnot_mk_eq_of_r1sMove {G G' : LongGaussDiagram} (h : R1sMove G G') :
    LongVKnot.mk G = LongVKnot.mk G' :=
  Quot.sound (Or.inl h)

/-- Diagrams related by a second Reidemeister move give the same long v-knot. -/
theorem longVKnot_mk_eq_of_r2Move {G G' : LongGaussDiagram} (h : R2Move G G') :
    LongVKnot.mk G = LongVKnot.mk G' :=
  Quot.sound (Or.inr (Or.inl h))

/-- Diagrams related by a third Reidemeister move give the same long v-knot. -/
theorem longVKnot_mk_eq_of_r3Move {G G' : LongGaussDiagram} (h : R3Move G G') :
    LongVKnot.mk G = LongVKnot.mk G' :=
  Quot.sound (Or.inr (Or.inr h))

/-- Every long v-knot has a diagram. -/
theorem longVKnot_exists_mk_eq (K : LongVKnot) : ∃ G, LongVKnot.mk G = K :=
  Quot.exists_rep K

/-- Two diagrams give the same long v-knot exactly when a finite chain of moves R1ˢ, R2, R3
and their inverses leads from one to the other. -/
theorem longVKnot_mk_eq_mk_iff (G G' : LongGaussDiagram) :
    LongVKnot.mk G = LongVKnot.mk G' ↔ Relation.EqvGen VMove G G' :=
  Quot.eq

/-- A kink may be turned over: the two positive kinks are the same long v-knot. -/
theorem longVKnot_mk_posKink : LongVKnot.mk posKink = LongVKnot.mk posKinkUnder :=
  longVKnot_mk_eq_of_r1sMove (by decide)

/-- Two crossings of opposite signs between the same two strands may be removed. -/
theorem longVKnot_mk_bigon : LongVKnot.mk bigon = LongVKnot.mk unknot :=
  longVKnot_mk_eq_of_r2Move (by decide)

theorem longVKnot_mk_triangle : LongVKnot.mk triangle = LongVKnot.mk triangleMoved :=
  longVKnot_mk_eq_of_r3Move (by decide)

/-- A positive kink followed by a negative kink is the trivial long v-knot, although no
single move removes the two kinks: a second Reidemeister move creates two crossings, a third
Reidemeister move follows, and two second Reidemeister moves remove the four crossings. -/
theorem longVKnot_mk_kinkPair : LongVKnot.mk kinkPair = LongVKnot.mk unknot := by
  have h1 : R2Move
      ⟨[Sum.inl (0, 1), Sum.inl (1, -1), Sum.inl (2, 1), Sum.inr (0, 1), Sum.inl (3, -1),
        Sum.inr (3, -1), Sum.inr (1, -1), Sum.inr (2, 1)], by decide⟩ kinkPair := by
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
  exact (longVKnot_mk_eq_of_r2Move h1).symm.trans ((longVKnot_mk_eq_of_r3Move h2).trans
    ((longVKnot_mk_eq_of_r2Move h3).trans (longVKnot_mk_eq_of_r2Move h4)))

/-- No single move of long v-knot diagrams removes the two kinks of `kinkPair`. -/
theorem not_vMove_kinkPair : ¬ VMove kinkPair unknot := by
  unfold VMove
  decide

/-- Exchanging two consecutive over passages is none of the moves of long v-knot diagrams. -/
theorem not_vMove_twoOver : ¬ VMove twoOver twoOverCrossed := by
  unfold VMove
  decide

/-- The relation OC holds between the long v-knots of `twoOver` and `twoOverCrossed`. -/
theorem ocRelated_twoOver :
    LongVKnot.OCRelated (LongVKnot.mk twoOver) (LongVKnot.mk twoOverCrossed) :=
  ⟨twoOver, twoOverCrossed, by decide, rfl, rfl⟩

/-! ### Framed long w-knots -/

/-- Every framed long w-knot has a diagram. -/
theorem exists_mk_eq (K : FramedLongWKnot) : ∃ G, FramedLongWKnot.mk G = K := by
  obtain ⟨V, rfl⟩ := Quot.exists_rep K
  obtain ⟨G, rfl⟩ := Quot.exists_rep V
  exact ⟨G, rfl⟩

/-- Diagrams of the same long v-knot give the same framed long w-knot. -/
theorem mk_eq_of_longVKnot_mk_eq {G G' : LongGaussDiagram}
    (h : LongVKnot.mk G = LongVKnot.mk G') : FramedLongWKnot.mk G = FramedLongWKnot.mk G' :=
  congrArg (Quot.mk LongVKnot.OCRelated) h

/-- Overcrossings commute: diagrams that differ by exchanging two consecutive over passages
give the same framed long w-knot. -/
theorem mk_eq_of_ocMove {G G' : LongGaussDiagram} (h : OCMove G G') :
    FramedLongWKnot.mk G = FramedLongWKnot.mk G' :=
  Quot.sound ⟨G, G', h, rfl, rfl⟩

theorem mk_posKink : FramedLongWKnot.mk posKink = FramedLongWKnot.mk posKinkUnder :=
  mk_eq_of_longVKnot_mk_eq longVKnot_mk_posKink

theorem mk_bigon : FramedLongWKnot.mk bigon = FramedLongWKnot.mk unknot :=
  mk_eq_of_longVKnot_mk_eq longVKnot_mk_bigon

theorem mk_triangle : FramedLongWKnot.mk triangle = FramedLongWKnot.mk triangleMoved :=
  mk_eq_of_longVKnot_mk_eq longVKnot_mk_triangle

theorem mk_kinkPair : FramedLongWKnot.mk kinkPair = FramedLongWKnot.mk unknot :=
  mk_eq_of_longVKnot_mk_eq longVKnot_mk_kinkPair

theorem mk_twoOver : FramedLongWKnot.mk twoOver = FramedLongWKnot.mk twoOverCrossed :=
  mk_eq_of_ocMove (by decide)

/-! ### The moves produce valid words -/

/-- The exchange of two consecutive over passages leaves a valid word, so the second diagram of
an OC move has that word with its arrows numbered again: the default of `ofWord`, the empty
diagram, is not used. -/
theorem word_of_ocMove {G G' : LongGaussDiagram} (h : OCMove G G') :
    FramedLongWKnot.mk G = FramedLongWKnot.mk G' ∧
      ∃ a b, G'.word = renumberSigned (swapLetters (Sum.inl a) (Sum.inl b) G.word) := by
  refine ⟨mk_eq_of_ocMove h, ?_⟩
  obtain ⟨a, -, b, -, hab, rfl⟩ := h
  exact ⟨a, b, LongGaussDiagram.word_ofWord
    (G.valid_word.swapLetters (hab.subset (by simp)) (hab.subset (by simp)))⟩

/-- The same for the moves of long v-knot diagrams: the second diagram has the word with the
kink turned over, with the two arrows removed, or with the three pairs of passages exchanged,
numbered again, and never the default of `ofWord`. -/
theorem word_of_vMove {G G' : LongGaussDiagram} (h : VMove G G') :
    FramedLongWKnot.mk G = FramedLongWKnot.mk G' ∧
      ((∃ a, G'.word = renumberSigned (swapLetters (Sum.inl a) (Sum.inr a) G.word)) ∨
        (∃ a b, G'.word = renumberSigned (deleteArrow b (deleteArrow a G.word))) ∨
        ∃ a b c, G'.word = renumberSigned (triangleSwap a b c G.word)) := by
  refine ⟨mk_eq_of_longVKnot_mk_eq (Quot.sound h), ?_⟩
  rcases h with ⟨a, ha, -, rfl⟩ | ⟨a, -, b, -, -, -, -, rfl⟩ | ⟨a, ha, b, hb, c, hc, -, -, -, -, -, -, rfl⟩
  · exact Or.inl ⟨a, LongGaussDiagram.word_ofWord (G.valid_word.swapLetters (mem_tails.1 ha)
      (G.valid_word.inr_mem_iff.2 (mem_tails.1 ha)))⟩
  · exact Or.inr (Or.inl ⟨a, b, LongGaussDiagram.word_ofWord
      ((G.valid_word.deleteArrow a).deleteArrow b)⟩)
  · exact Or.inr (Or.inr ⟨a, b, c, LongGaussDiagram.word_ofWord
      (G.valid_word.triangleSwap ha hb hc)⟩)

/-! ### Comparison with the classes of Gauss diagrams under the four moves together -/

/-- The long w-knot, in the sense of `WKnot.LongWKnot`, of a framed long w-knot: the class
of any of its diagrams under the four moves R1ˢ, R2, R3 and OC taken together. -/
def toLongWKnot : FramedLongWKnot → LongWKnot :=
  Quot.lift
    (Quot.lift LongWKnot.mk fun _ _ h => LongWKnot.mk_eq_of_wMove
      (h.elim Or.inl fun h => h.elim (fun h => Or.inr (Or.inl h))
        fun h => Or.inr (Or.inr (Or.inl h))))
    fun _ _ h => by
      obtain ⟨G, G', h, rfl, rfl⟩ := h
      exact LongWKnot.mk_eq_of_wMove (Or.inr (Or.inr (Or.inr h)))

theorem toLongWKnot_mk (G : LongGaussDiagram) :
    toLongWKnot (FramedLongWKnot.mk G) = LongWKnot.mk G :=
  rfl

/-- The framed long w-knots are the long w-knots of `WKnot.LongWKnot`: taking classes of
long v-knots under OC gives the same as taking classes of diagrams under R1ˢ, R2, R3 and OC
together. -/
theorem toLongWKnot_bijective : Function.Bijective toLongWKnot := by
  have hmove : ∀ G G' : LongGaussDiagram, WMove G G' →
      FramedLongWKnot.mk G = FramedLongWKnot.mk G' := by
    rintro G G' (h | h | h | h)
    · exact mk_eq_of_longVKnot_mk_eq (longVKnot_mk_eq_of_r1sMove h)
    · exact mk_eq_of_longVKnot_mk_eq (longVKnot_mk_eq_of_r2Move h)
    · exact mk_eq_of_longVKnot_mk_eq (longVKnot_mk_eq_of_r3Move h)
    · exact mk_eq_of_ocMove h
  have hleft : Function.LeftInverse (Quot.lift FramedLongWKnot.mk hmove) toLongWKnot := by
    intro K
    obtain ⟨G, rfl⟩ := exists_mk_eq K
    rfl
  have hright : Function.RightInverse (Quot.lift FramedLongWKnot.mk hmove) toLongWKnot := by
    intro K
    obtain ⟨G, rfl⟩ := LongWKnot.exists_mk_eq K
    rfl
  exact ⟨hleft.injective, hright.surjective⟩

/-- Two diagrams give the same framed long w-knot exactly when they give the same long
w-knot in the sense of `WKnot.LongWKnot`. -/
theorem mk_eq_mk_iff (G G' : LongGaussDiagram) :
    FramedLongWKnot.mk G = FramedLongWKnot.mk G' ↔ LongWKnot.mk G = LongWKnot.mk G' :=
  ⟨fun h => congrArg toLongWKnot h, fun h => toLongWKnot_bijective.1 h⟩

/-- Two diagrams give the same framed long w-knot exactly when a finite chain of moves R1ˢ,
R2, R3, OC and their inverses leads from one to the other. -/
theorem mk_eq_mk_iff_eqvGen (G G' : LongGaussDiagram) :
    FramedLongWKnot.mk G = FramedLongWKnot.mk G' ↔ Relation.EqvGen WMove G G' :=
  (mk_eq_mk_iff G G').trans Quot.eq

/-! ### Diagrams that stay apart -/

/-- The self-linking number, the sum of the signs of the crossings, is an invariant of
framed long w-knots. -/
theorem selfLinking_eq_of_mk_eq {G G' : LongGaussDiagram}
    (h : FramedLongWKnot.mk G = FramedLongWKnot.mk G') : G.selfLinking = G'.selfLinking :=
  LongGaussDiagram.signSum_eq_of_mk_eq ((mk_eq_mk_iff G G').1 h)

theorem selfLinking_posKink : posKink.selfLinking = 1 := by decide

theorem selfLinking_negKink : negKink.selfLinking = -1 := by decide

theorem selfLinking_trefoil : trefoil.selfLinking = 3 := by decide

/-- A kink cannot be removed: the first Reidemeister move does not hold for framed long
w-knots. -/
theorem mk_posKink_ne_mk_unknot : FramedLongWKnot.mk posKink ≠ FramedLongWKnot.mk unknot :=
  fun h => absurd (selfLinking_eq_of_mk_eq h) (by decide)

/-- A kink cannot be removed from a long v-knot either. -/
theorem longVKnot_mk_posKink_ne_mk_unknot : LongVKnot.mk posKink ≠ LongVKnot.mk unknot :=
  fun h => mk_posKink_ne_mk_unknot (mk_eq_of_longVKnot_mk_eq h)

/-- A positive kink and a negative kink are different framed long w-knots. -/
theorem mk_posKink_ne_mk_negKink : FramedLongWKnot.mk posKink ≠ FramedLongWKnot.mk negKink :=
  fun h => absurd (selfLinking_eq_of_mk_eq h) (by decide)

/-- Undercrossings do not commute: exchanging the two consecutive under passages of
`underPair` gives another framed long w-knot, though the self-linking numbers agree. -/
theorem mk_underPair_ne_mk_underPairSwapped :
    FramedLongWKnot.mk underPair ≠ FramedLongWKnot.mk underPairSwapped :=
  fun h => LongGaussDiagram.Sanity.mk_underPair_ne_mk_underPairSwapped
    ((mk_eq_mk_iff underPair underPairSwapped).1 h)

theorem selfLinking_underPair :
    underPair.selfLinking = 2 ∧ underPairSwapped.selfLinking = 2 := by decide

/-- The long trefoil is knotted as a framed long w-knot. -/
theorem mk_trefoil_ne_mk_unknot : FramedLongWKnot.mk trefoil ≠ FramedLongWKnot.mk unknot :=
  fun h => LongGaussDiagram.Sanity.mk_trefoil_ne_mk_unknot ((mk_eq_mk_iff trefoil unknot).1 h)

/-- Three positive kinks in a row have no pair of crossed arrows. -/
theorem crossCount_threeKinks : LongGaussDiagram.Sanity.crossCount threeKinks = 0 := by
  have hS : (tails threeKinks.word).toFinset = {(0, 1), (1, 1), (2, 1)} := by decide
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [LongGaussDiagram.Sanity.crossCount, expansionTerm, hS,
    expSum_triple (by decide) (by decide) (by decide), h2,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, h2, h1, h0,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    Finset.sum_insert (by decide), Finset.sum_singleton, Finset.sum_singleton]
  simp only [map_add, map_smul, LongGaussDiagram.Sanity.crossCoeff_ofWord]
  rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
    if_neg (by decide), if_neg (by decide)]
  simp

/-- The long trefoil is not a chain of three positive kinks, though both have self-linking
number `3`: the term of degree two of the expansion by cabling tells them apart. -/
theorem mk_trefoil_ne_mk_threeKinks :
    FramedLongWKnot.mk trefoil ≠ FramedLongWKnot.mk threeKinks := by
  intro h
  have hc := LongGaussDiagram.Sanity.crossCount_eq_of_mk_eq ((mk_eq_mk_iff trefoil threeKinks).1 h)
  have ht : LongGaussDiagram.Sanity.crossCount trefoil = 1 :=
    LongGaussDiagram.Sanity.crossCount_trefoil
  rw [ht, crossCount_threeKinks] at hc
  exact one_ne_zero hc

theorem selfLinking_threeKinks : threeKinks.selfLinking = 3 := by decide

end FramedLongWKnotSanity
