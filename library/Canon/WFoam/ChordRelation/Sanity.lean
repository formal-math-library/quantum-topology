import Canon.WFoam.ChordRelation
import Canon.WFoam.ChordSpace
import Canon.Lemmas.WFoam.RelSpan.Juxt
import Canon.Lemmas.WFoam.RelSpan.SwitchDeleteWen
import Canon.Lemmas.WFoam.ChordRel.Equivariance
import Canon.Lemmas.WFoam.ChordRel.OnSkeleton
import Canon.Lemmas.WFoam.ChordRel.Anywhere
import Canon.Lemmas.WFoam.ChordHomogeneous

/-!
# Tests for the relations of chord diagrams on trivalent graph skeleta

Chord diagrams are told from diagrams that are none. The relations are read on examples: the
ends of a chord are exchanged, chords are renumbered, edges are listed in another order, and
4T and VI are written out with their signs. They do not hold too much: a skeleton without
chords, a chord with neighbouring ends (the graphs are framed), and the difference of two
crossed and of two uncrossed chords are no relations. The operations are computed term by
term: the switch with a sign for every chord end and with the signs of the vertices, the
unzip with all lifts of the chord ends, and the three operations with two inputs. The
operations respect the relations and do not depend on the numbers of the vertices, on the
order of the edges, on which end names an edge or on the place on the edge at which a diagram is
inserted or stuck on; their terms lie on the skeleta made by the operations. The quotient by the relations is the space of the source, with a part for each skeleton
and degree; the parts are tested in `Canon/WFoam/ChordSpace/Sanity.lean`.
-/

namespace WFoamB

namespace ChordRelationSanity

open Diagram SKTG ChordSpace ChordRel

/-! ### Examples -/

/-- A strand with the word `w` of chord ends, for `n` chords. -/
def cstrand (w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] (List.replicate n ())

/-- A strand and a circle with the words `w` and `u` of chord ends, for `n` chords. -/
def ccircle (w u : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [u] (List.replicate n ())

/-- The bubble with chord ends on its four edges, for `n` chords: `w₀` on the edge below,
`w₁` on the right one of the two edges between the vertices, `w₂` on the left one, and `w₃`
on the edge above. -/
def cbubble (w₀ w₁ w₂ w₃ : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true] 0 [(End.tangle 0, w₀, End.leg 0 0), (End.leg 0 1, w₁, End.leg 1 2),
    (End.leg 0 2, w₂, End.leg 1 1), (End.leg 1 0, w₃, End.tangle 1)] [] (List.replicate n ())

/-- Two bubbles one above the other, with chord ends on the lowest edge (`w₀`) and on the edge
between the bubbles (`w`), for `n` chords. -/
def ctwoBubbles (w₀ w : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 2 [false, true, false, true] 0 [(End.tangle 0, w₀, End.leg 0 0),
    (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
    (End.leg 1 0, w, End.leg 2 0), (End.leg 2 1, [], End.leg 3 2),
    (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] (List.replicate n ())

/-- The noose without chords. -/
def cnoose : Diagram Unit :=
  Diagram.mk 1 [false] 0 [(End.leg 0 0, [], End.tangle 0), (End.leg 0 1, [], End.leg 0 2)] [] []

/-- The noose with the chord ends `w` on its stem and `u` on its circle, for one chord. -/
def chordedNoose (w u : List Mark) : Diagram Unit :=
  Diagram.mk 1 [false] 0 [(End.leg 0 0, w, End.tangle 0), (End.leg 0 1, u, End.leg 0 2)] [] [()]

/-- A strand with a chord, the bubble with a chord and the noose are chord diagrams. A strand
with a wen, a capped edge, a chord with one end only, an edge to a missing end and two strands
with four tangle ends are none. -/
theorem isChordDiagram_examples :
    IsChordDiagram (cstrand [Mark.over 0, Mark.under 0] 1) ∧
      IsChordDiagram (cbubble [Mark.over 0] [] [Mark.under 0] [] 1) ∧ IsChordDiagram cnoose ∧
      ¬IsChordDiagram (cstrand [Mark.wen] 0) ∧
      ¬IsChordDiagram (Diagram.mk 1 [] 1 [(End.tangle 0, [], End.cap 0)] [] []) ∧
      ¬IsChordDiagram (cstrand [Mark.over 0] 1) ∧
      ¬IsChordDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 2)] [] []) ∧
      ¬IsChordDiagram (Diagram.mk 4 [] 0
        [(End.tangle 0, [], End.tangle 1), (End.tangle 2, [], End.tangle 3)] [] []) := by
  decide

/-! ### The operations on diagrams -/

/-- The orientation switch reverses the edge and gives the sign `+` for a chord with both ends
on it and `-` for a chord with one end on it; it changes the sign of a vertex at which the
edge is not distinguished; an end at which there is no edge changes nothing. -/
theorem chordSwitch_values :
    chordUnary (Sum.inl (Sum.inl (End.tangle 0))) (cstrand [Mark.over 0, Mark.under 0] 1) =
      [(1, Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] []
        [()])] ∧
    chordUnary (Sum.inl (Sum.inl (End.leg 0 1))) (cbubble [] [Mark.over 0] [Mark.under 0] [] 1) =
      [(-1, Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 1 2, [Mark.over 0], End.leg 0 1), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()])] ∧
    chordUnary (Sum.inl (Sum.inl (End.leg 0 0))) (cstrand [] 0) = [(1, cstrand [] 0)] := by
  decide

/-- The unzip replaces a chord end on the edge by the sum of its two lifts; a chord with both
ends on the edge has four different lifts, all with the sign `+`. The edge may be named by
either of its ends, and an edge that cannot be unzipped is left alone. -/
theorem chordUnzip_values :
    chordUnary (Sum.inr (End.leg 1 0)) (ctwoBubbles [Mark.over 0] [Mark.under 0] 1) =
      [(1, Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [], End.leg 1 2),
          (End.leg 0 2, [Mark.under 0], End.leg 1 1), (End.tangle 0, [Mark.over 0], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] [()]),
        (1, Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [Mark.under 0], End.leg 1 2),
          (End.leg 0 2, [], End.leg 1 1), (End.tangle 0, [Mark.over 0], End.leg 0 0),
          (End.leg 1 0, [], End.tangle 1)] [] [()])] ∧
    chordUnary (Sum.inr (End.leg 2 0)) (ctwoBubbles [Mark.over 0] [Mark.under 0] 1) =
      chordUnary (Sum.inr (End.leg 1 0)) (ctwoBubbles [Mark.over 0] [Mark.under 0] 1) ∧
    (chordUnary (Sum.inr (End.leg 1 0))
      (ctwoBubbles [] [Mark.over 0, Mark.under 0] 1)).map Prod.fst = [1, 1, 1, 1] ∧
    ((chordUnary (Sum.inr (End.leg 1 0))
      (ctwoBubbles [] [Mark.over 0, Mark.under 0] 1)).map Prod.snd).Nodup ∧
    chordUnary (Sum.inr (End.leg 0 0)) (ctwoBubbles [] [Mark.over 0, Mark.under 0] 1) =
      [(1, ctwoBubbles [] [Mark.over 0, Mark.under 0] 1)] := by
  decide

/-- The switch of a distinguished edge with one chord end gives the sign `-` and leaves the
signs of the vertices alone, at the lower and at the upper vertex of the bubble. -/
theorem chordSwitch_distinguished :
    chordUnary (Sum.inl (Sum.inl (End.tangle 0))) (cbubble [Mark.over 0] [] [Mark.under 0] [] 1) =
      [(-1, Diagram.mk 2 [false, true] 0 [(End.leg 0 0, [Mark.over 0], End.tangle 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()])] ∧
    chordUnary (Sum.inl (Sum.inl (End.leg 1 0))) (cbubble [] [Mark.over 0] [] [Mark.under 0] 1) =
      [(-1, Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [Mark.over 0], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.tangle 1, [Mark.under 0], End.leg 1 0)] [] [()])] := by
  decide

/-- The middle edge of the two bubbles is not unzipped when its two vertices have the same
sign, nor when the two other edges at one of them are oriented against each other, nor when
it is named by an edge that is not distinguished. -/
theorem chordUnzip_refused :
    chordUnary (Sum.inr (End.leg 1 0))
        (Diagram.mk 2 [false, true, true, true] 0 [(End.tangle 0, [], End.leg 0 0),
          (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
          (End.leg 1 0, [], End.leg 2 0), (End.leg 2 1, [], End.leg 3 2),
          (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] []) =
      [(1, Diagram.mk 2 [false, true, true, true] 0 [(End.tangle 0, [], End.leg 0 0),
          (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
          (End.leg 1 0, [], End.leg 2 0), (End.leg 2 1, [], End.leg 3 2),
          (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] [])] ∧
    chordUnary (Sum.inr (End.leg 1 0))
        (Diagram.mk 2 [false, true, false, true] 0 [(End.tangle 0, [], End.leg 0 0),
          (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
          (End.leg 1 0, [], End.leg 2 0), (End.leg 3 2, [], End.leg 2 1),
          (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] []) =
      [(1, Diagram.mk 2 [false, true, false, true] 0 [(End.tangle 0, [], End.leg 0 0),
          (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
          (End.leg 1 0, [], End.leg 2 0), (End.leg 3 2, [], End.leg 2 1),
          (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] [] [])] ∧
    chordUnary (Sum.inr (End.leg 0 1)) (ctwoBubbles [] [Mark.over 0, Mark.under 0] 1) =
      [(1, ctwoBubbles [] [Mark.over 0, Mark.under 0] 1)] := by
  decide

/-- A strand with a chord is inserted into an edge of the bubble, the chord of the strand
numbered after that of the bubble. -/
theorem chordInsert_values :
    chordBinary (Sum.inl (Sum.inl (End.leg 0 1))) (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1)
        (cstrand [Mark.over 0, Mark.under 0] 1) =
      [(1, Diagram.mk 2 [false, true] 0
        [(End.leg 0 1, [Mark.over 1, Mark.under 1], End.leg 1 2),
          (End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 0),
          (End.leg 0 2, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] [(), ()])] := by
  decide

/-- The noose is stuck onto a strand with a chord at a vertex of either sign. -/
theorem chordStick_values :
    chordBinary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true)))
        (cstrand [Mark.over 0, Mark.under 0] 1) cnoose =
      [(1, Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 1 1),
        (End.leg 1 0, [Mark.over 0, Mark.under 0], End.tangle 1),
        (End.leg 0 0, [], End.leg 1 2), (End.leg 0 1, [], End.leg 0 2)] [] [()])] ∧
    chordBinary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), false)))
        (cstrand [Mark.over 0, Mark.under 0] 1) cnoose =
      [(1, Diagram.mk 2 [false, false] 0 [(End.tangle 0, [], End.leg 1 0),
        (End.leg 1 2, [Mark.over 0, Mark.under 0], End.tangle 1),
        (End.leg 0 0, [], End.leg 1 1), (End.leg 0 1, [], End.leg 0 2)] [] [()])] := by
  decide

/-- The union of a noose with a chord on its stem and one with a chord on its circle is one
diagram with two tangle ends: the end, the vertex and the chord of the second noose are
numbered after those of the first. -/
theorem chordUnion_values :
    chordBinary (Sum.inr (Sum.inl ())) (chordedNoose [Mark.over 0, Mark.under 0] [])
        (chordedNoose [] [Mark.over 0, Mark.under 0]) =
      [(1, Diagram.mk 2 [false, false] 0
        [(End.leg 0 0, [Mark.over 0, Mark.under 0], End.tangle 0),
          (End.leg 0 1, [], End.leg 0 2), (End.leg 1 0, [], End.tangle 1),
          (End.leg 1 1, [Mark.over 1, Mark.under 1], End.leg 1 2)] [] [(), ()])] ∧
    IsChordDiagram (Diagram.mk 2 [false, false] 0
        [(End.leg 0 0, [Mark.over 0, Mark.under 0], End.tangle 0),
          (End.leg 0 1, [], End.leg 0 2), (End.leg 1 0, [], End.tangle 1),
          (End.leg 1 1, [Mark.over 1, Mark.under 1], End.leg 1 2)] [] [(), ()]) := by
  decide

/-- Diagrams that do not fit the operation give no term: a union with a strand, an insertion
and a stick-on of a tangle with the wrong number of ends. -/
theorem chordBinary_not_fit :
    chordBinary (Sum.inr (Sum.inl ())) (cstrand [] 0) cnoose = [] ∧
    chordBinary (Sum.inl (Sum.inl (End.tangle 0))) (cstrand [] 0) cnoose = [] ∧
    chordBinary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) (cstrand [] 0)
      (cstrand [] 0) = [] := by
  decide

/-- The switch of a circle reads it backwards, with the sign `-` for three chord ends on it
and `+` for two; a number that names no circle changes nothing; a strand with a chord is
inserted into a circle. -/
theorem chordLoop_values :
    chordUnary (Sum.inl (Sum.inr 0))
        (ccircle [Mark.over 0] [Mark.under 0, Mark.over 1, Mark.under 1] 2) =
      [(-1, ccircle [Mark.over 0] [Mark.under 1, Mark.over 1, Mark.under 0] 2)] ∧
    chordUnary (Sum.inl (Sum.inr 0)) (ccircle [] [Mark.over 0, Mark.under 0] 1) =
      [(1, ccircle [] [Mark.under 0, Mark.over 0] 1)] ∧
    chordUnary (Sum.inl (Sum.inr 1)) (ccircle [Mark.over 0] [Mark.under 0] 1) =
      [(1, ccircle [Mark.over 0] [Mark.under 0] 1)] ∧
    chordBinary (Sum.inl (Sum.inr 0)) (ccircle [Mark.over 0] [Mark.under 0] 1)
        (cstrand [Mark.over 0, Mark.under 0] 1) =
      [(1, ccircle [Mark.over 0] [Mark.under 0, Mark.over 1, Mark.under 1] 2)] := by
  decide

/-- Switching an edge twice gives the diagram back with the sign `+` in both steps together,
and the unzip of an edge without chord ends gives one diagram. -/
theorem chordUnary_twice :
    chordUnary (Sum.inl (Sum.inl (End.tangle 1)))
        (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0, Mark.over 1],
          End.tangle 0)] [[Mark.under 1]] [(), ()]) =
      [(-1, ccircle [Mark.over 1, Mark.over 0, Mark.under 0] [Mark.under 1] 2)] ∧
    chordUnary (Sum.inl (Sum.inl (End.tangle 0)))
        (ccircle [Mark.over 1, Mark.over 0, Mark.under 0] [Mark.under 1] 2) =
      [(-1, Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0, Mark.over 1],
        End.tangle 0)] [[Mark.under 1]] [(), ()])] ∧
    (chordUnary (Sum.inr (End.leg 1 0)) (ctwoBubbles [] [] 0)).map Prod.fst = [1] := by
  decide

/-! ### Skeleta with one and with two ends -/

/-- The graphs have one or two ends: the noose has one end and the strand two, while the theta
graph with none and the star with three are no skeleta here. A bubble with both vertices
positive is a skeleton. -/
theorem ends_of_isChordDiagram :
    IsChordDiagram cnoose ∧ cnoose.ends = 1 ∧
      ¬IsChordDiagram (Diagram.mk 0 [false, true] 0 [(End.leg 0 0, [], End.leg 1 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1)] [] []) ∧
      ¬IsChordDiagram (Diagram.mk 3 [false] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.tangle 1), (End.leg 0 2, [], End.tangle 2)] [] []) ∧
      IsChordDiagram (Diagram.mk 2 [true, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] []) ∧
      ∀ d : Diagram Unit, IsChordDiagram d → d.ends = 1 ∨ d.ends = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun d hd => hd.2.2.2⟩ <;> decide

/-- When renumbering the chords gives a chord diagram again, it permutes their numbers. -/
theorem renumbering_permutes {d : Diagram Unit} (σ : ℕ → ℕ) (hd : IsChordDiagram d)
    (hd' : IsChordDiagram (d.mapMarks (Mark.map σ))) {c : ℕ} (hc : c < d.chords.length) :
    σ c < d.chords.length := by
  refine hd'.1.chord_lt (x := Mark.over (σ c)) ?_ rfl
  have hm : Mark.over c ∈ d.marks := ArrowFlow.over_mem_marks hd.1 hc
  rcases Diagram.mem_marks.1 hm with ⟨s, hs, h⟩ | ⟨w, hw, h⟩
  · exact Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩,
      List.mem_map.2 ⟨_, h, rfl⟩⟩)
  · exact Diagram.mem_marks.2 (Or.inr ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩,
      List.mem_map.2 ⟨_, h, rfl⟩⟩)

/-! ### The operations as the source describes them -/

/-- Two bubbles, each with a chord at its side edges, are composed by an insertion and the edge
between them is unzipped: one bubble with both chords, the first below the second. -/
theorem bubbles_unzipped :
    chordBinary (Sum.inl (Sum.inl (End.leg 1 0))) (cbubble [] [Mark.over 0] [Mark.under 0] [] 1)
        (cbubble [] [Mark.over 0] [Mark.under 0] [] 1) =
      [(1, Diagram.mk 2 [false, true, false, true] 0 [(End.leg 3 0, [], End.tangle 1),
        (End.leg 1 0, [], End.leg 2 0), (End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [Mark.over 0], End.leg 1 2), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 2 1, [Mark.over 1], End.leg 3 2),
        (End.leg 2 2, [Mark.under 1], End.leg 3 1)] [] [(), ()])] ∧
    ∃ t : Diagram Unit,
      chordUnary (Sum.inr (End.leg 1 0))
        (Diagram.mk 2 [false, true, false, true] 0 [(End.leg 3 0, [], End.tangle 1),
        (End.leg 1 0, [], End.leg 2 0), (End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [Mark.over 0], End.leg 1 2), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 2 1, [Mark.over 1], End.leg 3 2),
        (End.leg 2 2, [Mark.under 1], End.leg 3 1)] [] [(), ()]) = [(1, t)] ∧
      Relisted (cbubble [] [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] [] 2) t := by
  refine ⟨by decide, Diagram.mk 2 [false, true] 0
    [(End.leg 0 1, [Mark.over 0, Mark.over 1], End.leg 1 2),
      (End.leg 0 2, [Mark.under 0, Mark.under 1], End.leg 1 1),
      (End.leg 1 0, [], End.tangle 1), (End.tangle 0, [], End.leg 0 0)] [] [(), ()], ?_, ?_⟩ <;>
    decide

/-- A bubble with a chord is inserted into a side edge of another one, which makes a bubble
inside a bubble; the chord of the inserted one gets the next number. -/
theorem bubble_in_bubble :
    chordBinary (Sum.inl (Sum.inl (End.leg 0 1))) (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1)
        (cbubble [] [Mark.over 0] [Mark.under 0] [] 1) =
      [(1, Diagram.mk 2 [false, true, false, true] 0 [(End.leg 3 0, [], End.leg 1 2),
        (End.leg 0 1, [], End.leg 2 0), (End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 0),
        (End.leg 0 2, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 1),
        (End.leg 2 1, [Mark.over 1], End.leg 3 2),
        (End.leg 2 2, [Mark.under 1], End.leg 3 1)] [] [(), ()])] := by
  decide

/-- Composition of strands is a special case of the insertion: at the end of a strand it puts
the chords of the other strand before those of the first. The bare strand changes nothing. -/
theorem strands_composed :
    chordBinary (Sum.inl (Sum.inl (End.tangle 1))) (cstrand [Mark.over 0, Mark.under 0] 1)
        (cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2) =
      [(1, cstrand [Mark.over 1, Mark.over 2, Mark.under 1, Mark.under 2, Mark.over 0,
        Mark.under 0] 3)] ∧
    chordBinary (Sum.inl (Sum.inl (End.tangle 0))) (cstrand [Mark.over 0, Mark.under 0] 1)
        (cstrand [] 0) = [(1, cstrand [Mark.over 0, Mark.under 0] 1)] := by
  decide

/-- A tangle whose two edges at the ends both start there cannot be inserted, and a tangle with
two ends cannot be stuck on. -/
theorem chordInsert_not_fit :
    IsChordDiagram (Diagram.mk 2 [true, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.tangle 1, [], End.leg 1 0)] [] []) ∧
    chordBinary (Sum.inl (Sum.inl (End.tangle 0))) (cstrand [] 0)
      (Diagram.mk 2 [true, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.tangle 1, [], End.leg 1 0)] [] []) = [] := by
  decide

/-- The switch of an edge has one term, whose coefficient is `-1` to the number of chord ends
on the edge. -/
theorem chordSwitch_sign {d : Diagram Unit} {ε : End} {s : Strand} (h : d.strandAt ε = some s) :
    (chordUnary (Sum.inl (Sum.inl ε)) d).map Prod.fst = [(-1) ^ s.2.1.length] := by
  simp [chordUnary, chordSwitch, h]

/-- A word without wens has two distributions between two edges for each of its marks. -/
theorem length_splitWord : ∀ w : List Mark, Mark.wen ∉ w →
    (ArrowOp.splitWord w).length = 2 ^ w.length
  | [], _ => rfl
  | x :: t, h => by
    have hx : x ≠ Mark.wen := fun e => h (e ▸ List.mem_cons_self)
    have ih := length_splitWord t fun e => h (List.mem_cons_of_mem _ e)
    simp [ArrowOp.splitWord, hx, List.length_flatMap, ih, pow_succ, mul_comm]

/-- The unzip of an allowed edge with `n` chord ends has `2 ^ n` terms, each with the
coefficient `1`. -/
theorem chordUnzip_count {d : Diagram Unit} (hd : IsChordDiagram d) {v v' : ℕ} {w : List Mark}
    (hs : (End.leg v 0, w, End.leg v' 0) ∈ d.strands) (hu : Unzippable v v' d) :
    (chordUnary (Sum.inr (End.leg v 0)) d).length = 2 ^ w.length ∧
      ∀ t ∈ chordUnary (Sum.inr (End.leg v 0)) d, t.1 = 1 := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1
    (strandFrom_isSome_iff.2 (List.mem_map.2 ⟨_, hs, rfl⟩) :
      (d.strandFrom (End.leg v 0)).isSome)
  have h : t.1 = End.leg v 0 := of_decide_eq_true (List.find?_some (p := fun u : Strand =>
    decide (u.1 = End.leg v 0)) ht)
  have hts : t = (End.leg v 0, w, End.leg v' 0) :=
    List.inj_on_of_nodup_map (HasSkeleton.nodup_starts hd.1.1) (List.mem_of_find?_eq_some ht) hs h
  subst hts
  have e : chordUnary (Sum.inr (End.leg v 0)) d =
      (ArrowOp.splitWord w).map fun p => (1, unzipWith v v' p.1 p.2 d) := by
    show chordUnzip (End.leg v 0) d = _
    simp only [chordUnzip, End.leg] at ht ⊢
    simp [ht, chordUnzipFrom, End.leg, hu]
  rw [e]
  refine ⟨?_, fun t ht => ?_⟩
  · rw [List.length_map, length_splitWord w fun hw =>
      hd.2.2.1 (Diagram.mem_marks.2 (Or.inl ⟨_, hs, hw⟩))]
  · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ht
    rfl

/-- An edge has two names, its two ends: they give the same switch and the same unzip. -/
theorem chordUnary_either_end {d : Diagram Unit} (hd : IsChordDiagram d) {s : Strand}
    (hs : s ∈ d.strands) :
    chordUnary (Sum.inl (Sum.inl s.1)) d = chordUnary (Sum.inl (Sum.inl s.2.2)) d ∧
      chordUnary (Sum.inr s.1) d = chordUnary (Sum.inr s.2.2) d :=
  ⟨chordSwitch_either_end hd.1.1 hs, chordUnzip_either_end hd.1.1 hs⟩

/-- Switching an edge twice gives the diagram back, with the sign `+`. -/
theorem chordSwitch_involutive {d : Diagram Unit} (hd : IsChordDiagram d) (ε : End) :
    ∀ t ∈ chordUnary (Sum.inl (Sum.inl ε)) d, ∀ t' ∈ chordUnary (Sum.inl (Sum.inl ε)) t.2,
      t.1 * t'.1 = 1 ∧ t'.2 = d :=
  chordSwitch_twice hd ε

/-- The terms of the operations are chord diagrams with the chords of their inputs, and the
skeleton of a term is the operation applied to the skeleton. -/
theorem chord_operations_terms (i : Op₁) (j : Op₂) {a b : Diagram Unit} (ha : IsChordDiagram a)
    (hb : IsChordDiagram b) :
    (∀ t ∈ chordUnary i a, IsChordDiagram t.2 ∧ t.2.chords.length = a.chords.length ∧
      (t.2.skeleton : Diagram Unit) = graphUnary i a.skeleton) ∧
    (∀ t ∈ chordBinary j a b, IsChordDiagram t.2 ∧
      t.2.chords.length = a.chords.length + b.chords.length) := by
  refine ⟨fun t ht => ⟨isChordDiagram_of_mem_chordUnary i ha ht,
    length_chords_of_mem_chordUnary i a ht, skeleton_of_mem_chordUnary i ha ht⟩, fun t ht => ?_⟩
  unfold chordBinary at ht
  split_ifs at ht with hf
  · rw [List.mem_singleton] at ht
    subst ht
    exact ⟨isChordDiagram_glue j ha hb hf, length_chords_glue j ha hf⟩
  · simp at ht

/-- Exchanging the numbers of two consecutive vertices commutes with the switches and the
unzip; such exchanges make all renumberings. -/
theorem chordUnary_vertices {d : Diagram Unit} (hd : IsChordDiagram d) {g : ℕ → ℕ}
    (hg : IsAdjacentSwap d.vertices.length g) (i : Op₁) :
    ∃ g', (∀ k, g' (g' k) = k) ∧
      chordUnary (Sum.map (Sum.map (End.map id g id) id) (End.map id g id) i) (d.renumber g id) =
        (chordUnary i d).map fun t => (t.1, t.2.renumber g' id) :=
  chordUnary_renumber hd hg i

/-- Renumbering the vertices of the two inputs renumbers the vertices of the insertion, the
disjoint union and the stick-on. -/
theorem chordBinary_vertices {a b : Diagram Unit} (ha : IsChordDiagram a)
    (hb : IsChordDiagram b) {g g₂ : ℕ → ℕ} (hg : IsAdjacentSwap a.vertices.length g)
    (hg₂ : IsAdjacentSwap b.vertices.length g₂) (j : Op₂) :
    ∃ G : ℕ → ℕ, (∀ k, G (G k) = k) ∧
      chordBinary (Sum.map (Sum.map (End.map id g id) id)
          (Sum.map id (Prod.map (Sum.map (End.map id g id) id) id)) j)
          (a.renumber g id) (b.renumber g₂ id) =
        (chordBinary j a b).map fun t => (t.1, t.2.renumber G id) :=
  chordBinary_renumber ha hb hg.involutive (fun _ hk => hg.lt hk) hg₂.involutive
    (fun _ hk => hg₂.lt hk) j

section Relations

variable (K : Type*) [Field K]

/-! ### Formal combinations -/

/-- A listed chord diagram has its coefficient in the combination of a list. -/
theorem chordSum_cons (d : Diag) (z : ℤ) (ts : List (ℤ × Diagram Unit)) :
    chordSum K ((z, d.1) :: ts) = Finsupp.single d (z : K) + chordSum K ts := by
  unfold chordSum ArrowRel.formalSum
  ext e
  simp [Finsupp.single_apply, Subtype.ext_iff]

/-- The empty list gives zero, and a diagram that is no chord diagram has no share. -/
theorem chordSum_singleton_of_not {d : Diagram Unit} (h : ¬IsChordDiagram d) (z : ℤ) :
    chordSum K [(z, d)] = 0 ∧ chordSum K [] = 0 := by
  constructor
  · unfold chordSum ArrowRel.formalSum
    ext e
    simp [Finsupp.single_apply]
    exact fun h' => absurd (h' ▸ e.2) h
  · simp [chordSum, ArrowRel.formalSum]

/-- The operations with one and with two inputs on a chord diagram with coefficient one. -/
theorem lin_single (i : Op₁) (j : Op₂) (a b : Diag) :
    unaryLin K i (Finsupp.single a 1) = chordSum K (chordUnary i a.1) ∧
      binaryLin K j (Finsupp.single a 1) (Finsupp.single b 1) =
        chordSum K (chordBinary j a.1 b.1) := by
  simp [unaryLin, binaryLin]

/-! ### The relations hold -/

/-- The two ends of a chord may be exchanged. -/
theorem swap_ends :
    Finsupp.single (⟨ccircle [Mark.over 0] [Mark.under 0] 1, by decide⟩ : Diag) (1 : K) -
      Finsupp.single ⟨ccircle [Mark.under 0] [Mark.over 0] 1, by decide⟩ 1 ∈ ChordRel K :=
  Submodule.subset_span
    (Or.inl (Or.inl ⟨_, _, Or.inr (Or.inr ⟨0, by decide⟩), rfl⟩))

/-- The chords may be numbered differently, and the edges listed in another order. -/
theorem renumber_relist :
    Finsupp.single
        (⟨cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2, by decide⟩ : Diag)
        (1 : K) -
      Finsupp.single ⟨cstrand [Mark.over 1, Mark.over 0, Mark.under 1, Mark.under 0] 2,
        by decide⟩ 1 ∈ ChordRel K ∧
    Finsupp.single (⟨cbubble [Mark.over 0] [Mark.under 0] [] [] 1, by decide⟩ : Diag) (1 : K) -
      Finsupp.single ⟨Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [Mark.under 0], End.leg 1 2),
        (End.tangle 0, [Mark.over 0], End.leg 0 0), (End.leg 1 0, [], End.tangle 1),
        (End.leg 0 2, [], End.leg 1 1)] [] [()], by decide⟩ 1 ∈ ChordRel K :=
  ⟨Submodule.subset_span (Or.inl (Or.inl ⟨_, _,
      Or.inr (Or.inl ⟨fun c => if c = 0 then 1 else 0, by decide⟩), rfl⟩)),
    Submodule.subset_span (Or.inl (Or.inl ⟨_, _, Or.inl (by decide), rfl⟩))⟩

/-- Chords may also exchange their numbers where no 4T relation does it: a chord on a strand and
one on a circle, without neighbouring ends. -/
theorem renumber_apart :
    Finsupp.single (⟨ccircle [Mark.over 0, Mark.under 0] [Mark.over 1, Mark.under 1] 2,
        by decide⟩ : Diag) (1 : K) -
      Finsupp.single ⟨ccircle [Mark.over 1, Mark.under 1] [Mark.over 0, Mark.under 0] 2,
        by decide⟩ 1 ∈ ChordRel K :=
  Submodule.subset_span (Or.inl (Or.inl ⟨_, _,
    Or.inr (Or.inl ⟨fun c => if c = 0 then 1 else 0, by decide⟩), rfl⟩))

/-- 4T, on the bubble: a chord end passes an end of another chord on the right edge, plus the
same chord end passes the other end of that chord on the left edge. -/
theorem fourT_bubble :
    Finsupp.single (⟨cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2,
        by decide⟩ : Diag) (1 : K) -
      Finsupp.single ⟨cbubble [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1] [] 2,
        by decide⟩ 1 +
      (Finsupp.single ⟨cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2,
        by decide⟩ 1 -
      Finsupp.single ⟨cbubble [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0] [] 2,
        by decide⟩ 1) ∈ ChordRel K := by
  have t : ArrowRel.fourTTerms
      (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) 0 1 =
      [(1, cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2),
        (-1, cbubble [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1] [] 2),
        (1, cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2),
        (-1, cbubble [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0] [] 2)] := by
    decide
  have h : chordSum K (ArrowRel.fourTTerms
      (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) 0 1) ∈ ChordRel K :=
    Submodule.subset_span
      (Or.inl (Or.inr ⟨⟨cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2,
        by decide⟩, 0, 1, by decide, by decide, by decide, rfl⟩))
  have c := fun (d : Diagram Unit) (hd : IsChordDiagram d) (z : ℤ) ts =>
    chordSum_cons K ⟨d, hd⟩ z ts
  have h₁ : IsChordDiagram
      (cbubble [Mark.over 0] [Mark.under 0, Mark.over 1] [Mark.under 1] [] 2) := by decide
  have h₂ : IsChordDiagram
      (cbubble [Mark.over 0] [Mark.over 1, Mark.under 0] [Mark.under 1] [] 2) := by decide
  have h₃ : IsChordDiagram
      (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 0, Mark.under 1] [] 2) := by decide
  have h₄ : IsChordDiagram
      (cbubble [Mark.over 0] [Mark.over 1] [Mark.under 1, Mark.under 0] [] 2) := by decide
  rw [t, c _ h₁, c _ h₂, c _ h₃, c _ h₄] at h
  convert h using 1
  simp [chordSum, ArrowRel.formalSum, sub_eq_add_neg, add_assoc]

/-- A consequence of 4T without any vertex: a chord with both ends on a strand passes the end
of a chord that leads to a circle. The two diagrams with the moving end on the circle are one,
started at different points of the circle. -/
theorem fourT_strand_circle :
    Finsupp.single (⟨ccircle [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2,
        by decide⟩ : Diag) (1 : K) -
      Finsupp.single ⟨ccircle [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2,
        by decide⟩ 1 ∈ ChordRel K := by
  have t : ArrowRel.fourTTerms (ccircle [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2)
      0 1 = [(1, ccircle [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2),
        (-1, ccircle [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2),
        (1, ccircle [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2),
        (-1, ccircle [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2)] := by
    decide
  have h₁ : IsChordDiagram
      (ccircle [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2) := by decide
  have h₂ : IsChordDiagram
      (ccircle [Mark.over 0, Mark.over 1, Mark.under 0] [Mark.under 1] 2) := by decide
  have h₃ : IsChordDiagram
      (ccircle [Mark.over 0, Mark.over 1] [Mark.under 0, Mark.under 1] 2) := by decide
  have h₄ : IsChordDiagram
      (ccircle [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] 2) := by decide
  have h : chordSum K (ArrowRel.fourTTerms
      (ccircle [Mark.over 0, Mark.under 0, Mark.over 1] [Mark.under 1] 2) 0 1) ∈ ChordRel K :=
    Submodule.subset_span
      (Or.inl (Or.inr ⟨⟨_, h₁⟩, 0, 1, by decide +revert, by decide +revert, by decide, rfl⟩))
  have h' : Finsupp.single (⟨_, h₃⟩ : Diag) (1 : K) - Finsupp.single ⟨_, h₄⟩ 1 ∈ ChordRel K :=
    Submodule.subset_span (Or.inl (Or.inl ⟨_, _, Or.inl (by decide +revert), rfl⟩))
  have c := fun (d : Diagram Unit) (hd : IsChordDiagram d) (z : ℤ) ts =>
    chordSum_cons K ⟨d, hd⟩ z ts
  rw [t, c _ h₁, c _ h₂, c _ h₃, c _ h₄] at h
  convert Submodule.sub_mem _ h h' using 1
  simp [chordSum, ArrowRel.formalSum, sub_eq_add_neg, add_assoc]

/-- VI at the lower vertex of the bubble, all of whose edges point up: a chord end on the edge
below the vertex is the sum of the same chord end on the two edges above it. -/
theorem vi_bubble :
    Finsupp.single (⟨cbubble [Mark.over 0, Mark.under 0] [] [] [] 1, by decide⟩ : Diag) (1 : K) -
      Finsupp.single ⟨cbubble [Mark.over 0] [Mark.under 0] [] [] 1, by decide⟩ 1 -
      Finsupp.single ⟨cbubble [Mark.over 0] [] [Mark.under 0] [] 1, by decide⟩ 1 ∈
        ChordRel K := by
  have t : ArrowRel.viTerms (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) 0 (Mark.under 0) =
      [(1, cbubble [Mark.over 0, Mark.under 0] [] [] [] 1),
        (-1, cbubble [Mark.over 0] [Mark.under 0] [] [] 1),
        (-1, cbubble [Mark.over 0] [] [Mark.under 0] [] 1)] := by
    decide
  have h : chordSum K (ArrowRel.viTerms (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) 0
      (Mark.under 0)) ∈ ChordRel K :=
    Submodule.subset_span
      (Or.inr ⟨⟨cbubble [Mark.over 0, Mark.under 0] [] [] [] 1, by decide⟩, 0, Mark.under 0,
        by decide, by decide, rfl⟩)
  have c := fun (d : Diagram Unit) (hd : IsChordDiagram d) (z : ℤ) ts =>
    chordSum_cons K ⟨d, hd⟩ z ts
  have h₁ : IsChordDiagram (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) := by decide
  have h₂ : IsChordDiagram (cbubble [Mark.over 0] [Mark.under 0] [] [] 1) := by decide
  have h₃ : IsChordDiagram (cbubble [Mark.over 0] [] [Mark.under 0] [] 1) := by decide
  rw [t, c _ h₁, c _ h₂, c _ h₃] at h
  convert h using 1
  simp [chordSum, ArrowRel.formalSum, sub_eq_add_neg, add_assoc]

/-! ### The relations do not hold too much -/

/-- The sum of the coefficients of the diagrams with a property, on a combination given by a
list: only the listed chord diagrams count. -/
theorem linearCombination_indicator (p : Diagram Unit → Prop) [DecidablePred p]
    (ts : List (ℤ × Diagram Unit)) :
    Finsupp.linearCombination K (fun d : Diag => if p d.1 then (1 : K) else 0) (chordSum K ts) =
      ((ts.map fun t => if IsChordDiagram t.2 ∧ p t.2 then t.1 else 0).sum : ℤ) := by
  induction ts with
  | nil => simp [chordSum, ArrowRel.formalSum]
  | cons t ts ih =>
    by_cases ht : IsChordDiagram t.2
    · rw [show t = (t.1, (⟨t.2, ht⟩ : Diag).1) from rfl, chordSum_cons, map_add,
        Finsupp.linearCombination_single, ih]
      by_cases hp : p t.2 <;> simp [hp, ht]
    · have e : chordSum K (t :: ts) = chordSum K ts := by
        unfold chordSum ArrowRel.formalSum
        ext d
        have ne : t.2 ≠ d.1 := fun h => ht (h ▸ d.2)
        simp [ne]
      rw [e, ih]
      simp [ht]

/-- The sum of the coefficients of the diagrams with a property vanishes on a combination none
of whose listed diagrams has it. -/
theorem indicator_eq_zero (p : Diagram Unit → Prop) [DecidablePred p]
    (ts : List (ℤ × Diagram Unit)) (h : ∀ t ∈ ts, ¬p t.2) :
    ((ts.map fun t => if IsChordDiagram t.2 ∧ p t.2 then t.1 else 0).sum : ℤ) = 0 := by
  rw [List.map_congr_left fun t ht => if_neg fun hp => h t ht hp.2]
  simp

/-- A combination in which the coefficients of the diagrams with a property `p` do not add up
to zero is no relation, when two writings of a diagram share `p` and when these coefficients
add up to zero in 4T and in VI. -/
theorem not_mem_of_indicator (p : Diagram Unit → Prop) [DecidablePred p]
    (hw : ∀ d d' : Diag, Rewritten d.1 d'.1 → (p d.1 ↔ p d'.1))
    (hf : ∀ (d : Diag) (a b : ℕ), a < d.1.chords.length → b < d.1.chords.length → a ≠ b →
      ((ArrowRel.fourTTerms d.1 a b).map fun t =>
        if IsChordDiagram t.2 ∧ p t.2 then t.1 else 0).sum = 0)
    (hv : ∀ (d : Diag) (v : ℕ) (m : Mark), v < d.1.vertices.length → m ∈ d.1.marks →
      ((ArrowRel.viTerms d.1 v m).map fun t =>
        if IsChordDiagram t.2 ∧ p t.2 then t.1 else 0).sum = 0)
    {r : Diag →₀ K}
    (hr : Finsupp.linearCombination K (fun d : Diag => if p d.1 then (1 : K) else 0) r ≠ 0) :
    r ∉ ChordRel K := by
  intro hm
  have key : ChordRel K ≤ LinearMap.ker
      (Finsupp.linearCombination K fun d : Diag => if p d.1 then (1 : K) else 0) := by
    refine Submodule.span_le.2 fun r hr => ?_
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    rcases hr with (⟨d, d', h, rfl⟩ | ⟨d, a, b, ha, hb, hab, rfl⟩) | ⟨d, v, m, h1, h2, rfl⟩
    · simp [hw d d' h]
    · rw [linearCombination_indicator, hf d a b ha hb hab, Int.cast_zero]
    · rw [linearCombination_indicator, hv d v m h1 h2, Int.cast_zero]
  exact hr (LinearMap.mem_ker.1 (key hm))

/-- The skeleta without chords are no relations: the bare strand and the noose. -/
theorem skeleton_not_mem :
    Finsupp.single (⟨cstrand [] 0, by decide⟩ : Diag) (1 : K) ∉ ChordRel K ∧
      Finsupp.single (⟨cnoose, by decide⟩ : Diag) (1 : K) ∉ ChordRel K := by
  have hw : ∀ d d' : Diag, Rewritten d.1 d'.1 →
      (d.1.chords.length = 0 ↔ d'.1.chords.length = 0) := by
    intro d d' h
    rcases h with h | ⟨σ, h⟩ | ⟨c, h⟩
    · rw [h.2.2.2.1]
    · rw [h]; rfl
    · rw [h]; rfl
  constructor <;> refine not_mem_of_indicator K (fun d => d.chords.length = 0) hw
    (fun d a b ha _ _ => indicator_eq_zero (fun d => d.chords.length = 0) _ fun t ht => ?_)
    (fun d v m _ hm => indicator_eq_zero (fun d => d.chords.length = 0) _ fun t ht => ?_) ?_
  any_goals simp [cstrand, cnoose]; done
  all_goals first
    | (simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
       have e : t.2.chords = d.1.chords := by rcases ht with rfl | rfl | rfl | rfl <;> rfl
       rw [e]; omega)
    | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
       show ¬d.1.chords.length = 0
       rcases ArrowFlow.mark_cases m with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
       · have := d.2.1.chord_lt hm (c := c) rfl; omega
       · have := d.2.1.chord_lt hm (c := c) rfl; omega
       · exact absurd hm d.2.2.2.1)

/-- There is no one-term relation, the graphs being framed: a chord with neighbouring ends
on a strand is no relation, and neither is its difference from the bare strand. -/
theorem isolated_chord_not_mem :
    Finsupp.single (⟨cstrand [Mark.over 0, Mark.under 0] 1, by decide⟩ : Diag) (1 : K) ∉
        ChordRel K ∧
      Finsupp.single (⟨cstrand [Mark.over 0, Mark.under 0] 1, by decide⟩ : Diag) (1 : K) -
        Finsupp.single ⟨cstrand [] 0, by decide⟩ 1 ∉ ChordRel K := by
  have hw : ∀ d d' : Diag, Rewritten d.1 d'.1 →
      ((d.1.vertices = [] ∧ d.1.chords.length = 1) ↔
        d'.1.vertices = [] ∧ d'.1.chords.length = 1) := by
    intro d d' h
    rcases h with h | ⟨σ, h⟩ | ⟨c, h⟩
    · rw [h.2.1, h.2.2.2.1]
    · rw [h]; rfl
    · rw [h]; rfl
  constructor <;> refine not_mem_of_indicator K
    (fun d => d.vertices = [] ∧ d.chords.length = 1) hw
    (fun d a b ha hb hab =>
      indicator_eq_zero (fun d => d.vertices = [] ∧ d.chords.length = 1) _ fun t ht => ?_)
    (fun d v m hv _ =>
      indicator_eq_zero (fun d => d.vertices = [] ∧ d.chords.length = 1) _ fun t ht => ?_) ?_
  any_goals simp [cstrand]; done
  all_goals rintro ⟨h1, h2⟩
  all_goals first
    | (simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
       have e : t.2.chords = d.1.chords := by rcases ht with rfl | rfl | rfl | rfl <;> rfl
       rw [e] at h2; omega)
    | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
       have e : d.1.vertices = [] := h1
       rw [e] at hv
       simp at hv)

/-- The chord numbers along the edges of a strand with two crossed chords. -/
def Crossed (d : Diagram Unit) : Prop :=
  d.vertices = [] ∧ d.loops = [] ∧ d.ends = 2 ∧ d.chords.length = 2 ∧
    d.strands.map (fun s => s.2.1.map Mark.chord) ∈
      [[[some 0, some 1, some 0, some 1]], [[some 1, some 0, some 1, some 0]]]

instance : DecidablePred Crossed := fun d => by unfold Crossed; infer_instance

/-- The marks of two chords. -/
def twoChordMarks : List Mark :=
  [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1]

/-- A chord diagram with two chords on a strand is one of the two directed strands with a
word of the four chord ends. -/
theorem strand_two_chords {d : Diagram Unit} (hd : IsChordDiagram d) (hv : d.vertices = [])
    (hl : d.loops = []) (he : d.ends = 2) (hc : d.chords.length = 2) :
    ∃ w ∈ twoChordMarks.permutations', ∃ p ∈ [((0 : ℕ), (1 : ℕ)), (1, 0)],
      d = Diagram.mk 2 [] 0 [(End.tangle p.1, w, End.tangle p.2)] [] [(), ()] := by
  have hs : d.strandEnds.Perm [End.tangle 0, End.tangle 1] := by
    have h := hd.1.1
    rw [skeletonEnds_eq, hv, he, hd.2.1] at h
    exact h
  obtain ⟨⟨x, w, y⟩, hst⟩ : ∃ s, d.strands = [s] := by
    have hlen := hs.length_eq
    unfold Diagram.strandEnds at hlen
    match hS : d.strands with
    | [] => rw [hS] at hlen; simp at hlen
    | [s] => exact ⟨s, rfl⟩
    | _ :: _ :: t => rw [hS] at hlen; simp at hlen
  have hxy : [x, y].Perm [End.tangle 0, End.tangle 1] := by
    unfold Diagram.strandEnds at hs
    rw [hst] at hs
    simpa using hs
  have hw : w.Perm twoChordMarks := by
    have h := hd.1.2
    have hm : d.marks = w := by
      unfold Diagram.marks Diagram.words
      rw [hst, hl]
      simp
    have hnw : w.filter (fun z => z ≠ Mark.wen) = w :=
      List.filter_eq_self.2 fun z hz => decide_eq_true fun h => hd.2.2.1 (hm ▸ (h ▸ hz))
    rw [hm, hnw, hc] at h
    exact h
  have hcs : d.chords = [(), ()] := eq_of_length_eq_unit (by rw [hc]; rfl)
  have hd' : d = Diagram.mk d.ends d.vertices d.caps d.strands d.loops d.chords := rfl
  refine ⟨w, List.mem_permutations'.2 hw, ?_⟩
  have hx : x = End.tangle 0 ∨ x = End.tangle 1 := by simpa using hxy.subset List.mem_cons_self
  have hy : y = End.tangle 0 ∨ y = End.tangle 1 := by
    simpa using hxy.subset (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [hd', he, hv, hd.2.1, hst, hl, hcs]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd hxy (by decide)
  · exact ⟨(0, 1), by simp, rfl⟩
  · exact ⟨(1, 0), by simp, rfl⟩
  · exact absurd hxy (by decide)

/-- Two writings of a diagram are crossed together. -/
theorem crossed_of_rewritten {d d' : Diagram Unit} (hd : IsChordDiagram d)
    (hd' : IsChordDiagram d') (hr : Rewritten d d') : Crossed d ↔ Crossed d' := by
  by_cases hP : d.vertices = [] ∧ d.loops = [] ∧ d.ends = 2 ∧ d.chords.length = 2
  swap
  · refine iff_of_false (fun h => hP ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩) fun h => hP ?_
    obtain ⟨h1, h2, h3, h4, -⟩ := h
    rcases hr with h' | ⟨σ, rfl⟩ | ⟨c, rfl⟩
    · refine ⟨h'.2.1.symm.trans h1, ?_, h'.1.symm.trans h3, by rw [← h'.2.2.2.1]; exact h4⟩
      have := congrArg List.length h'.2.2.2.2.2
      rw [h2] at this
      simpa using this.symm
    · exact ⟨h1, by simpa [Diagram.mapMarks] using h2, h3, h4⟩
    · exact ⟨h1, by simpa [Diagram.swapMarks, Diagram.mapMarks] using h2, h3, h4⟩
  obtain ⟨hv, hl, he, hc⟩ := hP
  obtain ⟨w, hw, p, hp, rfl⟩ := strand_two_chords hd hv hl he hc
  have hlt : ∀ z ∈ w, ∀ c, z.chord = some c → c = 0 ∨ c = 1 := by
    intro z hz c hzc
    have := (List.mem_permutations'.1 hw).subset hz
    simp only [twoChordMarks, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;>
      simp only [Mark.chord, Option.some.injEq] at hzc <;> omega
  rcases hr with h | ⟨σ, rfl⟩ | ⟨c, rfl⟩
  · have hs : d'.strands = [(End.tangle p.1, w, End.tangle p.2)] :=
      List.perm_singleton.1 h.2.2.2.2.1
    have hl' : d'.loops = [] := by
      have := congrArg List.length h.2.2.2.2.2
      simpa using this
    have e : d' = Diagram.mk d'.ends d'.vertices d'.caps d'.strands d'.loops d'.chords := rfl
    rw [e, h.1, h.2.1, h.2.2.1, hs, hl', h.2.2.2.1]
    rfl
  · have hσ : ∀ c < 2, σ c < 2 := fun c hc' => by
      have hm : Mark.over (σ c) ∈ ((Diagram.mk 2 [] 0 [(End.tangle p.1, w, End.tangle p.2)] []
          [(), ()] : Diagram Unit).mapMarks (Mark.map σ)).marks := by
        refine Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨_, List.mem_singleton_self _,
          rfl⟩, ?_⟩)
        refine List.mem_map.2 ⟨Mark.over c, (List.mem_permutations'.1 hw).symm.subset ?_, rfl⟩
        rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl <;> simp [twoChordMarks]
      exact hd'.1.chord_lt hm rfl
    let τ : Fin 2 × Fin 2 := (⟨σ 0, hσ 0 (by omega)⟩, ⟨σ 1, hσ 1 (by omega)⟩)
    have hmap : w.map (Mark.map σ) =
        w.map (Mark.map fun c => if c = 0 then (τ.1 : ℕ) else (τ.2 : ℕ)) := by
      refine List.map_congr_left fun z hz => ?_
      rcases ArrowFlow.mark_cases z with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
      · rcases hlt _ hz c rfl with rfl | rfl <;> rfl
      · rcases hlt _ hz c rfl with rfl | rfl <;> rfl
      · rfl
    have key : ∀ w ∈ twoChordMarks.permutations', ∀ p ∈ [((0 : ℕ), (1 : ℕ)), (1, 0)],
        ∀ a b : Fin 2,
        IsChordDiagram (Diagram.mk 2 [] 0 [(End.tangle p.1, w.map (Mark.map fun c =>
          if c = 0 then (a : ℕ) else (b : ℕ)), End.tangle p.2)] [] [(), ()]) →
        (Crossed (Diagram.mk 2 [] 0 [(End.tangle p.1, w.map (Mark.map fun c =>
          if c = 0 then (a : ℕ) else (b : ℕ)), End.tangle p.2)] [] [(), ()]) ↔
        Crossed (Diagram.mk 2 [] 0 [(End.tangle p.1, w, End.tangle p.2)] [] [(), ()])) := by
      decide +kernel
    have e : (Diagram.mk 2 [] 0 [(End.tangle p.1, w, End.tangle p.2)] [] [(), ()] :
        Diagram Unit).mapMarks (Mark.map σ) = Diagram.mk 2 [] 0
        [(End.tangle p.1, w.map (Mark.map σ), End.tangle p.2)] [] [(), ()] := rfl
    rw [e, hmap] at hd' ⊢
    exact (key w hw p hp τ.1 τ.2 hd').symm
  · have e : ∀ g : Mark → Mark,
        (Diagram.mk 2 [] 0 [(End.tangle p.1, w, End.tangle p.2)] [] [(), ()] :
          Diagram Unit).mapMarks g = Diagram.mk 2 [] 0
          [(End.tangle p.1, w.map g, End.tangle p.2)] [] [(), ()] := fun _ => rfl
    have e' : ∀ z ∈ w, (if z = Mark.over c then Mark.under c
        else if z = Mark.under c then Mark.over c else z).chord = z.chord := fun z _ => by
      split_ifs with h1 h2
      · rw [h1]; rfl
      · rw [h2]; rfl
      · rfl
    unfold Diagram.swapMarks
    rw [e]
    simp only [Crossed, vertices_mk, loops_mk, ends_mk, chords_mk, strands_mk, List.map_cons,
      List.map_nil, List.map_map, Function.comp_def, List.map_congr_left e']

/-- Two crossed chords on a strand differ from two chords side by side. -/
theorem crossed_sub_not_mem :
    Finsupp.single
        (⟨cstrand [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1] 2, by decide⟩ : Diag)
        (1 : K) -
      Finsupp.single ⟨cstrand [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1] 2,
        by decide⟩ 1 ∉ ChordRel K := by
  refine not_mem_of_indicator K Crossed (fun d d' h => crossed_of_rewritten d.2 d'.2 h) ?_ ?_ ?_
  · rintro ⟨d, hd⟩ a b ha hb hab
    by_cases hP : d.vertices = [] ∧ d.loops = [] ∧ d.ends = 2 ∧ d.chords.length = 2
    swap
    · refine indicator_eq_zero _ _ fun t ht h => hP ?_
      simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
      obtain ⟨h1, h2, h3, h4, -⟩ := h
      rcases ht with rfl | rfl | rfl | rfl <;>
        exact ⟨h1, List.map_eq_nil_iff.1 h2, h3, h4⟩
    obtain ⟨hv, hl, he, hc⟩ := hP
    obtain ⟨w, hw, p, hp, rfl⟩ := strand_two_chords hd hv hl he hc
    have key : ∀ w ∈ twoChordMarks.permutations', ∀ p ∈ [((0 : ℕ), (1 : ℕ)), (1, 0)],
        ∀ a b : Fin 2, a ≠ b →
        (((ArrowRel.fourTTerms (Diagram.mk 2 [] 0 [(End.tangle p.1, w, End.tangle p.2)] []
          [(), ()]) a b).map fun t =>
            if IsChordDiagram t.2 ∧ Crossed t.2 then t.1 else 0).sum = 0) := by
      decide +kernel
    exact key w hw p hp ⟨a, hc ▸ ha⟩ ⟨b, hc ▸ hb⟩ (by simpa [Fin.ext_iff] using hab)
  · rintro ⟨d, hd⟩ v m hv -
    refine indicator_eq_zero _ _ fun t ht => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
    rintro ⟨h, -⟩
    have e : d.vertices = [] := h
    simp [e] at hv
  · simp [cstrand, Crossed, Mark.chord]

/-! ### The operations act on the classes -/

/-- The operations send relations to relations, in each of their inputs, so they act on chord
diagrams modulo 4T and VI. -/
theorem operations_keep_relations (i : Op₁) (j : Op₂) {x : Diag →₀ K} (hx : x ∈ ChordRel K)
    (y : Diag →₀ K) :
    unaryLin K i x ∈ ChordRel K ∧ binaryLin K j x y ∈ ChordRel K ∧
      binaryLin K j y x ∈ ChordRel K :=
  ⟨le_comap_unaryLin i hx, le_comap_binaryLin_flip j y hx, le_comap_binaryLin j y hx⟩

/-- Two writings of one chord diagram have the same images modulo the relations: the order of
the edges, the numbers of the chords and the order of the two ends of a chord are immaterial
to the operations. -/
theorem operations_writings (i : Op₁) (j : Op₂) (d d' e : Diag) (h : Rewritten d.1 d'.1) :
    chordSum K (chordUnary i d.1) - chordSum K (chordUnary i d'.1) ∈ ChordRel K ∧
      chordSum K (chordBinary j d.1 e.1) - chordSum K (chordBinary j d'.1 e.1) ∈ ChordRel K ∧
      chordSum K (chordBinary j e.1 d.1) - chordSum K (chordBinary j e.1 d'.1) ∈ ChordRel K := by
  have hr : Finsupp.single d (1 : K) - Finsupp.single d' 1 ∈ ChordRel K :=
    Submodule.subset_span (Or.inl (Or.inl ⟨d, d', h, rfl⟩))
  obtain ⟨h1, h2, h3⟩ := operations_keep_relations K i j hr (Finsupp.single e 1)
  rw [map_sub] at h1 h3
  rw [map_sub, LinearMap.sub_apply] at h2
  simp only [unaryLin, binaryLin, Finsupp.linearCombination_single, one_smul]
    at h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- A chord diagram may be inserted anywhere into an edge: after any number `m` of the chord ends
of the edge, the result is the same modulo the relations. -/
theorem insert_anywhere {T S : Diagram Unit} (hT : IsChordDiagram T) (hS : IsChordDiagram S)
    (h : Insertable S) {ε : End} {s : Strand} (hs : T.strandAt ε = some s) (m : ℕ) :
    chordSum K [(1, insertAfter s m T S)] -
      chordSum K (chordBinary (Sum.inl (Sum.inl ε)) T S) ∈ ChordRel K := by
  rw [chordBinary, if_pos ⟨Option.isSome_of_eq_some hs, h⟩]
  exact insertAfter_sub_mem hT hS h hs m

/-- A chord diagram with one end may be stuck on anywhere along an edge: after any number `m` of
the chord ends of the edge, the result is the same modulo the relations. -/
theorem stick_anywhere {T S : Diagram Unit} (hT : IsChordDiagram T) (hS : IsChordDiagram S)
    (h : S.ends = 1) {ε : End} {s : Strand} (hs : T.strandAt ε = some s) (m : ℕ) (sg : Bool) :
    chordSum K [(1, stickAfter s m sg T S)] -
      chordSum K (chordBinary (Sum.inr (Sum.inr (Sum.inl ε, sg))) T S) ∈ ChordRel K := by
  rw [chordBinary, if_pos ⟨Option.isSome_of_eq_some hs, h⟩]
  exact stickAfter_sub_mem hT hS h hs m sg

/-! ### The terms and the signs of the relations -/

/-- Every diagram of a 4T or VI relation is a chord diagram with as many chords, on the same
vertices with the same signs and the same ends of its edges. -/
theorem relation_terms {d : Diagram Unit} (hd : IsChordDiagram d) {a b v : ℕ} {m : Mark}
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b)
    (hv : v < d.vertices.length) (hm : m ∈ d.marks) :
    ∀ t ∈ ArrowRel.fourTTerms d a b ++ ArrowRel.viTerms d v m,
      IsChordDiagram t.2 ∧ t.2.chords.length = d.chords.length ∧ t.2.ends = d.ends ∧
        t.2.vertices = d.vertices ∧
        (t.2.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2)) := by
  intro t ht
  rcases List.mem_append.1 ht with h | h
  · obtain ⟨h1, h2⟩ := of_mem_fourTTerms hd ha hb hab h
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at h
    refine ⟨h1, ?_, h2.1, h2.2.1, h2.2.2.1⟩
    rcases h with rfl | rfl | rfl | rfl <;> rfl
  · obtain ⟨h1, h2⟩ := of_mem_viTerms hd hv hm h
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 h
    exact ⟨h1, rfl, h2.1, h2.2.1, h2.2.2.1⟩

/-- VI at the lower vertex of a bubble whose right edge points down: the chord end on that
edge now enters with the sign `+`. -/
theorem vi_switched :
    Finsupp.single (⟨Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0],
        End.leg 0 0), (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()], by decide⟩ : Diag) (1 : K) +
      Finsupp.single ⟨Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 0),
        (End.leg 1 2, [Mark.under 0], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()], by decide⟩ 1 -
      Finsupp.single ⟨Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 0),
        (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [()], by decide⟩ 1 ∈ ChordRel K := by
  have h₁ : IsChordDiagram (Diagram.mk 2 [true, false] 0 [(End.tangle 0,
      [Mark.over 0, Mark.under 0], End.leg 0 0), (End.leg 1 2, [], End.leg 0 1),
      (End.leg 0 2, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] [()]) := by decide
  have h₂ : IsChordDiagram (Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0],
      End.leg 0 0), (End.leg 1 2, [Mark.under 0], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
      (End.leg 1 0, [], End.tangle 1)] [] [()]) := by decide
  have h₃ : IsChordDiagram (Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0],
      End.leg 0 0), (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
      (End.leg 1 0, [], End.tangle 1)] [] [()]) := by decide
  have t : ArrowRel.viTerms (Diagram.mk 2 [true, false] 0 [(End.tangle 0,
      [Mark.over 0, Mark.under 0], End.leg 0 0), (End.leg 1 2, [], End.leg 0 1),
      (End.leg 0 2, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] [()]) 0 (Mark.under 0) =
      [(1, Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0],
          End.leg 0 0), (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
          (End.leg 1 0, [], End.tangle 1)] [] [()]),
        (1, Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 0),
          (End.leg 1 2, [Mark.under 0], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
          (End.leg 1 0, [], End.tangle 1)] [] [()]),
        (-1, Diagram.mk 2 [true, false] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 0),
          (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [Mark.under 0], End.leg 1 1),
          (End.leg 1 0, [], End.tangle 1)] [] [()])] := by
    decide
  have h : chordSum K (ArrowRel.viTerms (⟨_, h₁⟩ : Diag).1 0 (Mark.under 0)) ∈ ChordRel K :=
    Submodule.subset_span
      (Or.inr ⟨⟨_, h₁⟩, 0, Mark.under 0, by decide +revert, by decide +revert, rfl⟩)
  have c := fun (d : Diagram Unit) (hd : IsChordDiagram d) (z : ℤ) ts =>
    chordSum_cons K ⟨d, hd⟩ z ts
  rw [t, c _ h₁, c _ h₂, c _ h₃] at h
  convert h using 1
  simp [chordSum, ArrowRel.formalSum, sub_eq_add_neg, add_assoc]

/-- The shape of the bubble with one chord, none of whose ends is on the left edge. -/
def RightOnly (d : Diagram Unit) : Prop :=
  d.vertices = [false, true] ∧ d.chords.length = 1 ∧
    (d.strands.map fun s => (s.1, s.2.2)).Perm [(End.tangle 0, End.leg 0 0),
      (End.leg 0 1, End.leg 1 2), (End.leg 0 2, End.leg 1 1), (End.leg 1 0, End.tangle 1)] ∧
    ∀ s ∈ d.strands, s.1 = End.leg 0 2 → s.2.1 = []

instance : DecidablePred RightOnly := fun d => by unfold RightOnly; infer_instance

/-- The signs of VI matter: in characteristic zero, the sum of the three diagrams of a relation
at a vertex, all with the sign `+`, is no relation. -/
theorem vi_unsigned_not_mem :
    Finsupp.single (⟨cbubble [Mark.over 0, Mark.under 0] [] [] [] 1, by decide⟩ : Diag) (1 : ℚ) +
      Finsupp.single ⟨cbubble [Mark.over 0] [Mark.under 0] [] [] 1, by decide⟩ 1 +
      Finsupp.single ⟨cbubble [Mark.over 0] [] [Mark.under 0] [] 1, by decide⟩ 1 ∉
        ChordRel ℚ := by
  refine not_mem_of_indicator ℚ RightOnly ?_ ?_ ?_ ?_
  · intro d d' h
    have hs := h.sameShape
    unfold RightOnly
    rw [hs.2.1]
    have hc : d'.1.chords = d.1.chords := by
      rcases h with h | ⟨σ, h⟩ | ⟨c, h⟩
      · exact h.2.2.2.1
      · rw [h]; rfl
      · rw [h]; rfl
    rw [hc]
    refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact ⟨fun hp => hs.2.2.1.trans hp, fun hp => hs.2.2.1.symm.trans hp⟩
    rcases h with h | ⟨σ, h⟩ | ⟨c, h⟩
    · exact ⟨fun k s hm => k s (h.2.2.2.2.1.mem_iff.1 hm),
        fun k s hm => k s (h.2.2.2.2.1.mem_iff.2 hm)⟩
    all_goals
      rw [h]
      simp only [Diagram.swapMarks, Diagram.mapMarks, setStrands, setLoops, strands_mk,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, List.map_eq_nil_iff]
  · intro d a b ha hb hab
    refine indicator_eq_zero RightOnly _ fun t ht h => ?_
    simp only [ArrowRel.fourTTerms, List.mem_cons, List.not_mem_nil, or_false] at ht
    have e : t.2.chords = d.1.chords := by rcases ht with rfl | rfl | rfl | rfl <;> rfl
    have := e ▸ h.2.1
    omega
  · rintro ⟨d, hd⟩ v m hv hm
    by_cases hP : d.vertices = [false, true] ∧ d.chords.length = 1 ∧
        (d.strands.map fun s => (s.1, s.2.2)).Perm [(End.tangle 0, End.leg 0 0),
          (End.leg 0 1, End.leg 1 2), (End.leg 0 2, End.leg 1 1), (End.leg 1 0, End.tangle 1)] ∧
        ∀ s ∈ d.strands, s.1 = End.leg 0 2 → ∀ z ∈ s.2.1, z = m
    swap
    · refine indicator_eq_zero RightOnly _ fun t ht h => hP ?_
      have hs := (of_mem_viTerms hd hv hm ht).2
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
      refine ⟨hs.2.1 ▸ h.1, h.2.1, hs.2.2.1.symm.trans h.2.2.1, fun s hsm h2 z hz => ?_⟩
      by_contra hne
      have he := h.2.2.2
      simp only [Diagram.insertAt, Diagram.bindMarks, setStrands, setLoops, strands_mk,
        List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at he
      have := he s hsm
      split_ifs at this
      all_goals
        simp only [List.append_eq_nil_iff, List.cons_ne_self, imp_false, and_false] at this
      all_goals first
        | exact this h2
        | (have hz' : z ∈ s.2.1.flatMap fun e => if e = m then [] else [e] :=
            List.mem_flatMap.2 ⟨z, hz, by simp [hne]⟩
           rw [this h2] at hz'
           exact List.not_mem_nil hz')
    obtain ⟨h1, h2, h3, h4⟩ := hP
    have key : ∀ t ∈ ArrowRel.viTerms d v m, IsChordDiagram t.2 ∧
        t.2.vertices = [false, true] ∧ t.2.chords.length = 1 ∧
        (t.2.strands.map fun s => (s.1, s.2.2)).Perm [(End.tangle 0, End.leg 0 0),
          (End.leg 0 1, End.leg 1 2), (End.leg 0 2, End.leg 1 1), (End.leg 1 0, End.tangle 1)] :=
      fun t ht => by
        obtain ⟨g1, g2⟩ := of_mem_viTerms hd hv hm ht
        obtain ⟨l, -, rfl⟩ := List.mem_map.1 ht
        exact ⟨g1, g2.2.1.trans h1, h2, g2.2.2.1.trans h3⟩
    have hmem : (End.leg 0 2, End.leg 1 1) ∈ d.strands.map fun s => (s.1, s.2.2) :=
      h3.mem_iff.2 (by simp)
    have hsnd : ∀ s ∈ d.strands, s.1 = End.leg 0 2 → s.2.2 = End.leg 1 1 := fun s hs e => by
      have := h3.subset (List.mem_map.2 ⟨s, hs, rfl⟩)
      simp [e, End.leg, End.tangle, Prod.ext_iff] at this
      rcases this with h | h | h
      · exact absurd (congrArg (fun e => e == (Sum.inr (Sum.inl (0, 2)) : End)) h.1) (by decide)
      · exact h.2
      · exact absurd (congrArg (fun e => e == (Sum.inr (Sum.inl (0, 2)) : End)) h.1) (by decide)
    have hins : ∀ l : Leg,
        RightOnly (Diagram.insertAt (End.leg v l) m
          (d.bindMarks fun e => if e = m then [] else [e])) ↔
          ¬(End.leg v l = End.leg 0 2 ∨ End.leg v l = End.leg 1 1) := by
      intro l
      obtain ⟨-, g1, g2, g3⟩ := key _ (List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩)
      constructor
      · intro hR hl
        obtain ⟨s, hs, e⟩ := List.mem_map.1 hmem
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have := hR.2.2.2
        simp only [Diagram.insertAt, Diagram.bindMarks, setStrands, setLoops, strands_mk,
          List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at this
        have := this s hs
        have hne : End.leg 0 2 ≠ End.leg 1 1 := by decide
        rcases hl with hl | hl <;> rw [hl] at this <;> simp [e1, e2, hne] at this
      · intro hl
        refine ⟨g1, g2, g3, fun s hs e => ?_⟩
        simp only [Diagram.insertAt, Diagram.bindMarks, setStrands, setLoops, strands_mk,
          List.mem_map] at hs
        obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hs
        split_ifs at e ⊢ with c1 c2
        · exact absurd (Or.inl (c1.symm.trans e)) hl
        · exact absurd (Or.inr (c2.symm.trans (hsnd u hu e))) hl
        · exact List.flatMap_eq_nil_iff.2 fun z hz => if_pos (h4 u hu e z hz)
    have hin : ∀ e : End, d.isOut e = decide (e ∈ [End.leg 0 0, End.leg 1 2, End.leg 1 1,
        End.tangle 1]) := fun e => by
      rw [Bool.eq_iff_iff, isOut_iff, decide_eq_true_iff]
      have := (h3.map Prod.snd).mem_iff (a := e)
      simpa [Diagram.stops, Function.comp_def] using this
    have hsum : ((ArrowRel.viTerms d v m).map fun t =>
        if IsChordDiagram t.2 ∧ RightOnly t.2 then t.1 else 0) =
        (List.finRange 3).map fun l =>
          if End.leg v l = End.leg 0 2 ∨ End.leg v l = End.leg 1 1 then 0
          else if End.leg v l ∈ [End.leg 0 0, End.leg 1 2, End.leg 1 1, End.tangle 1] then 1
          else (-1 : ℤ) := by
      unfold ArrowRel.viTerms
      rw [List.map_map]
      refine List.map_congr_left fun l _ => ?_
      simp only [Function.comp_apply, hin, decide_eq_true_eq,
        and_iff_right (key _ (List.mem_map.2 ⟨l, List.mem_finRange l, rfl⟩)).1, hins]
      split_ifs <;> rfl
    rw [hsum]
    have hv2 : v < 2 := by simpa [h1] using hv
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl <;> decide
  · have h₁ : RightOnly (cbubble [Mark.over 0, Mark.under 0] [] [] [] 1) := by decide
    have h₂ : RightOnly (cbubble [Mark.over 0] [Mark.under 0] [] [] 1) := by decide
    have h₃ : ¬RightOnly (cbubble [Mark.over 0] [] [Mark.under 0] [] 1) := by decide
    simp only [map_add, Finsupp.linearCombination_single, if_pos h₁, if_pos h₂, if_neg h₃]
    norm_num

end Relations

/-! ### The spaces of chord diagrams -/

/-- The quotient `𝒜ᵘ`: its part on the skeleton `s` in degree `m` consists of the classes of the
combinations of chord diagrams with `m` chords on `s`, and two combinations have the same class
exactly when they differ by a relation. -/
theorem chordSpace_eq_quotient (K : Type*) [Field K] (s : sKTGSig.Kind) (m : ℕ) :
    (ChordSpace K s m : Set (ChordSpace.Raw K)) = ChordSpace.mk K ''
        Finsupp.supported K K {d : Diag | IsOn s d.1 ∧ d.1.chords.length = m} ∧
      ∀ x y, ChordSpace.mk K x = ChordSpace.mk K y ↔ x - y ∈ ChordRel K := by
  refine ⟨?_, fun x y => Submodule.Quotient.eq _⟩
  have h0 (d : Diag) : ChordSpace.of K d.1 = ChordSpace.mk K (Finsupp.single d 1) := by
    rw [ChordSpace.of, chordSum_cons, (chordSum_singleton_of_not K
      (d := cstrand [Mark.wen] 0) (by decide) 1).2, Int.cast_one, add_zero]
  rw [← Submodule.map_coe, Finsupp.supported_eq_span_single, Submodule.map_span, ← Set.image_comp]
  refine congrArg (fun S => SetLike.coe (Submodule.span K S)) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨d, hd, hm, rfl⟩
    exact ⟨⟨d, hd.1⟩, ⟨hd, hm⟩, (h0 ⟨d, hd.1⟩).symm⟩
  · rintro ⟨d, ⟨hd, hm⟩, rfl⟩
    exact ⟨d.1, hd, hm, (h0 d).symm⟩

end ChordRelationSanity

end WFoamB
