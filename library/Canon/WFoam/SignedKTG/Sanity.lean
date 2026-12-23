import Canon.WFoam.SignedKTG
import Canon.Lemmas.WFoam.Valid
import Canon.Lemmas.WFoam.Wenjugation
import Canon.Lemmas.WFoam.SKTG.Isotopy.Operations
import Canon.Lemmas.WFoam.SKTG.Renumber
import Canon.Lemmas.WFoam.SKTG.RenumberLoops
import Canon.Lemmas.WFoam.SKTG.Tricolour
import Canon.Lemmas.WFoam.SKTG.Writhe

/-!
# Tests for the signed knotted trivalent graphs

Plane diagrams are told from Gauss diagrams that cannot be drawn in the plane: the trefoil
with its two possible triples of signs, the virtual trefoil, linked and unlinked circles,
kinks, and the two ways to join two vertices by a pair of edges, of which one needs a
crossing of a forced sign. The Reidemeister moves are computed on examples, a kink is not
removed by a single move, and isotopy, the equivalence relation that the moves generate,
keeps the skeleton and, without vertices, the writhe. The orientation switch, the unzip, the insertion, the
disjoint union and the stick-on are computed on examples, and their results are again plane
diagrams, with the number of tangle ends that the source gives. Isotopic inputs give isotopic
results, and the numbers of the vertices and closed components serve only to name them.
Planarity is also given without a count of faces, the writhe of a knot is invariant, and the
operations obey laws: a switch made twice is undone, a tangle may be put anywhere into an edge, and
a stick-on is an insertion.
-/

namespace WFoamB

namespace SKTGSanity

open WFoamB.Diagram SKTG

/-! ### Examples of diagrams -/

/-- A bare strand from the end `0` to the end `1`. -/
def strand : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- A strand with one crossing with itself, of sign `s`, on which the passages follow each
other as in `w`. -/
def kink (w : List Mark) (s : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, w, End.tangle 1)] [] [s]

/-- The long trefoil: a strand with three crossings that passes alternately over and under,
with the signs `a`, `b`, `c`. -/
def trefoil (a b c : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1, Mark.over 2, Mark.under 0,
    Mark.over 1, Mark.under 2], End.tangle 1)] [] [a, b, c]

/-- The Gauss diagram of the virtual trefoil: a strand that passes over two crossings and then
under them in the same order. -/
def virtualTrefoil (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1, Mark.under 0, Mark.under 1],
    End.tangle 1)] [] [a, b]

/-- A strand and a circle that are linked once: the strand passes over the circle and then
under it. -/
def hopf (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
    [[Mark.under 0, Mark.over 1]] [a, b]

/-- A strand that passes twice over a circle. -/
def overlap (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 1)]
    [[Mark.under 1, Mark.under 0]] [a, b]

/-- The bubble: an edge splits at the vertex `0` of sign `s` into two edges that merge at the
vertex `1` of sign `t`; at both vertices the single edge is distinguished, and the two edges
carry the words `w₁` (the edge on the right, from the leg `1` of the vertex `0`) and `w₂`. -/
def bubble (s t : Bool) (w₁ w₂ : List Mark) (cs : List Bool) : Diagram Bool :=
  Diagram.mk 2 [s, t] 0 [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, w₁, End.leg 1 2),
    (End.leg 0 2, w₂, End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] cs

/-- The two vertices of the bubble joined the other way: the leg `1` of the one to the leg `1`
of the other. -/
def twisted (w₁ w₂ : List Mark) (cs : List Bool) : Diagram Bool :=
  Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, w₁, End.leg 1 1),
    (End.leg 0 2, w₂, End.leg 1 2), (End.leg 1 0, [], End.tangle 1)] [] cs

/-- Two bubbles one after the other, the edge between them carrying the word `w`, with
closed components `loops`. -/
def twoBubbles (w : List Mark) (cs : List Bool) (loops : List (List Mark)) : Diagram Bool :=
  Diagram.mk 2 [false, true, false, true] 0 [(End.tangle 0, [], End.leg 0 0),
    (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
    (End.leg 1 0, w, End.leg 2 0), (End.leg 2 1, [], End.leg 3 2),
    (End.leg 2 2, [], End.leg 3 1), (End.leg 3 0, [], End.tangle 1)] loops cs

/-- The bubble with a circle that crosses the edge below the vertex `0` twice, over it when
`up` is true and under it otherwise. -/
def ring (up : Bool) (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [false, true] 0
    [(End.tangle 0, if up then [Mark.under 0, Mark.under 1] else [Mark.over 0, Mark.over 1],
      End.leg 0 0), (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
      (End.leg 1 0, [], End.tangle 1)]
    [if up then [Mark.over 0, Mark.over 1] else [Mark.under 0, Mark.under 1]] [a, b]

/-- A strand with three kinks one after the other, all of sign `s`: the unknotted strand of the
framing of the trefoil with crossings of sign `s`. -/
def threeKinks (s : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1,
    Mark.over 2, Mark.under 2], End.tangle 1)] [] [s, s, s]

/-- A bare strand next to `n` circles without crossings. -/
def circles (n : ℕ) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] (List.replicate n []) []

/-- A strand linked once with the second of two circles, the first circle lying apart. -/
def hopfApart : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
    [[], [Mark.under 0, Mark.over 1]] [true, true]

/-- A tangle with one end and one negative vertex with a loop at its two legs that are not
distinguished, drawn without crossings. -/
def looped {σ : Type} : Diagram σ :=
  Diagram.mk 1 [false] 0 [(End.leg 0 0, [], End.tangle 0), (End.leg 0 1, [], End.leg 0 2)] [] []

/-- A tangle with two ends in which an edge splits twice and merges twice, the two splits at
negative and the two merges at positive vertices, so that the bracketing of three strands
changes from `(12)3` to `1(23)`. -/
def rebracket {σ : Type} : Diagram σ :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 0),
      (End.leg 0 1, [], End.leg 2 2), (End.leg 1 2, [], End.leg 3 1),
      (End.leg 1 1, [], End.leg 2 1), (End.leg 2 0, [], End.leg 3 2),
      (End.leg 3 0, [], End.tangle 1)] [] []

/-! ### Plane diagrams -/

/-- The bare strand, the kinks of both signs and both orders of their passages, the bubble
with any signs of its vertices, and two bubbles are diagrams of knotted graphs. -/
theorem isDiagram_examples :
    IsDiagram strand ∧
    (∀ s, IsDiagram (kink [Mark.over 0, Mark.under 0] s) ∧
      IsDiagram (kink [Mark.under 0, Mark.over 0] s)) ∧
    (∀ s t, IsDiagram (bubble s t [] [] [])) ∧ IsDiagram (twoBubbles [] [] []) := by
  decide +kernel

/-- The trefoil is a plane diagram exactly when its three crossings have the same sign. -/
theorem isDiagram_trefoil (a b c : Bool) : IsDiagram (trefoil a b c) ↔ a = b ∧ b = c := by
  revert a b c
  decide +kernel

/-- The Gauss diagram of the virtual trefoil is not a plane diagram, whatever the signs. -/
theorem not_isDiagram_virtualTrefoil (a b : Bool) : ¬ IsDiagram (virtualTrefoil a b) := by
  revert a b
  decide +kernel

/-- A strand and a circle linked once form a plane diagram exactly when the two crossings
have the same sign; a strand that passes twice over a circle, exactly when they have opposite
signs. -/
theorem isDiagram_two_components (a b : Bool) :
    (IsDiagram (hopf a b) ↔ a = b) ∧ (IsDiagram (overlap a b) ↔ a ≠ b) := by
  revert a b
  decide +kernel

/-- A plane diagram need not be connected: a strand with a kink next to a circle with a kink
is a plane diagram, for any signs of the two crossings. -/
theorem isDiagram_split (a b : Bool) :
    IsDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)]
      [[Mark.over 1, Mark.under 1]] [a, b]) := by
  revert a b
  decide +kernel

/-- The cyclic order at the vertices is part of a plane diagram. Two vertices whose legs `1`
are joined to each other, and likewise their legs `2`, do not form a plane diagram without
crossings; with one crossing of the two edges they do, and the sign of the crossing is
forced: negative when the edge from the leg `1` of the lower vertex passes over, positive
when it passes under. -/
theorem isDiagram_twisted (s : Bool) :
    ¬ IsDiagram (twisted [] [] []) ∧
    (IsDiagram (twisted [Mark.over 0] [Mark.under 0] [s]) ↔ s = false) ∧
    (IsDiagram (twisted [Mark.under 0] [Mark.over 0] [s]) ↔ s = true) := by
  revert s
  decide +kernel

/-- A diagram of a knotted graph has one or two tangle ends, no caps and no wens, is valid
and is planar: a circle alone, a tangle with four ends, a capped strand, a strand with a wen,
a strand with a passage of a crossing that it does not have, and the virtual trefoil are not
diagrams of knotted graphs. -/
theorem not_isDiagram_examples :
    ¬ IsDiagram (Diagram.mk 0 [] 0 [] [[]] []) ∧
    ¬ IsDiagram (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
      (End.tangle 1, [], End.tangle 3)] [] []) ∧
    ¬ IsDiagram (Diagram.mk 1 [] 1 [(End.tangle 0, [], End.cap 0)] [] []) ∧
    ¬ IsDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.wen], End.tangle 1)] [] []) ∧
    ¬ IsDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 1)] [] []) ∧
    ¬ IsDiagram (virtualTrefoil true true) := by
  decide +kernel

/-! ### The Reidemeister moves -/

/-- The closure of the braid in which the first of three strands passes over the second and
then over the third, and the second then over the third, cut open on the first strand: the
second strand closes up to a circle. -/
def braidA : Diagram Bool :=
  Diagram.mk 2 [] 0
    [(End.tangle 0, [Mark.over 0, Mark.over 1, Mark.under 1, Mark.under 2], End.tangle 1)]
    [[Mark.under 0, Mark.over 2]] [true, true, true]

/-- The same closure for the braid with the three crossings in the other order. -/
def braidB : Diagram Bool :=
  Diagram.mk 2 [] 0
    [(End.tangle 0, [Mark.over 1, Mark.over 0, Mark.under 2, Mark.under 1], End.tangle 1)]
    [[Mark.over 2, Mark.under 0]] [true, true, true]

/-- The spun first move turns a kink over and keeps its sign. -/
theorem move_kink (s : Bool) :
    Move (kink [Mark.over 0, Mark.under 0] s) (kink [Mark.under 0, Mark.over 0] s) := by
  revert s
  decide +kernel

/-- The graphs are framed: no single move removes a kink or changes its sign. -/
theorem not_move_kink (s : Bool) :
    ¬ Move (kink [Mark.over 0, Mark.under 0] s) strand ∧
    ¬ Move (kink [Mark.under 0, Mark.over 0] s) strand ∧
    ¬ Move (kink [Mark.over 0, Mark.under 0] s) (kink [Mark.over 0, Mark.under 0] (!s)) ∧
    ¬ Move (kink [Mark.over 0, Mark.under 0] s) (kink [Mark.under 0, Mark.over 0] (!s)) := by
  revert s
  decide +kernel

/-- The second move removes the two crossings of a strand that passes twice over a circle,
and the two crossings of a circle that lies over an edge of the bubble; it does not unlink a
strand and a circle that are linked once. -/
theorem move_r2 :
    Move (overlap true false)
      (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] []) ∧
    Move (ring true true false)
      (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [[]] []) ∧
    ¬ Move (hopf true true)
      (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] []) := by
  decide +kernel

/-- The third move relates the closures of the two braids, in both directions. -/
theorem move_r3 : Move braidA braidB ∧ Move braidB braidA := by
  decide +kernel

/-- The fourth move. A circle that lies over the edge below the lower vertex of the bubble is
moved over that vertex: its crossing next to the vertex is replaced by crossings with the two
other edges, with the signs that the plane prescribes. The same holds for a circle under the
edge, and when one of the three edges at the vertex is reversed first. -/
theorem move_slide :
    Move (ring true true false)
      (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [Mark.under 0], End.leg 0 0),
        (End.leg 0 1, [Mark.under 1], End.leg 1 2), (End.leg 0 2, [Mark.under 2], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [[Mark.over 0, Mark.over 1, Mark.over 2]]
        [true, false, false]) ∧
    Move (ring false false true)
      (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 0),
        (End.leg 0 1, [Mark.over 1], End.leg 1 2), (End.leg 0 2, [Mark.over 2], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [[Mark.under 0, Mark.under 1, Mark.under 2]]
        [false, true, true]) ∧
    ∀ up, ∀ ε ∈ [End.leg 0 0, End.leg 0 1, End.leg 0 2],
      Move (unary (Sum.inl (Sum.inl ε)) (ring up true false))
        (slide up 0 0 1 (unary (Sum.inl (Sum.inl ε)) (ring up true false))) := by
  have h : ∀ {up : Bool} {d : Diagram Bool}, IsDiagram d → IsDiagram (slide up 0 0 1 d) →
      0 < d.vertices.length → 1 < d.chords.length →
      NextTo (if up then Mark.under 1 else Mark.over 1) (End.leg 0 0) d →
      Move d (slide up 0 0 1 d) := fun h1 h2 hv hc hn =>
    ⟨h1, h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, 0, List.mem_range.2 hv, 0, 1, List.mem_range.2 hc, hn, rfl⟩))))⟩
  refine ⟨h (up := true) ?_ ?_ ?_ ?_ ?_, h (up := false) ?_ ?_ ?_ ?_ ?_, fun up ε hε =>
    h ?_ ?_ ?_ ?_ ?_⟩
  all_goals first | decide +kernel | (revert up ε; decide +kernel)

/-- The signs after the fourth move are forced: the diagram obtained from the result of the
move by changing the sign of one of the two crossings with the other edges, or of both, is
not a plane diagram. -/
theorem slide_signs :
    (slide true 0 0 1 (ring true true false)).chords = [true, false, false] ∧
    ¬ IsDiagram ((slide true 0 0 1 (ring true true false)).setChords [true, true, false]) ∧
    ¬ IsDiagram ((slide true 0 0 1 (ring true true false)).setChords [true, false, true]) ∧
    ¬ IsDiagram ((slide true 0 0 1 (ring true true false)).setChords [true, true, true]) := by
  decide +kernel

/-- Only plane diagrams are related by a move: the fourth move applied to the ring with a
wrong sign is not one, and neither is the renumbering of the crossings of the virtual
trefoil. -/
theorem not_move_of_not_isDiagram :
    ¬ Move (ring true true true) (slide true 0 0 1 (ring true true true)) ∧
    ¬ Move (virtualTrefoil true true) ((virtualTrefoil true true).swapChords 0 1) := by
  decide +kernel

/-! ### Isotopy -/

/-- Isotopy contains the moves, forwards and backwards, and their composites: the two kinks
of one sign are isotopic; a strand next to a circle is isotopic to the strand that passes
twice over the circle; the closures of the two braids are isotopic; and the ring moved over
the vertex of the bubble is isotopic to the bubble next to a circle, by the fourth move
backwards and then the second move. -/
theorem isotopic_examples (s : Bool) :
    Isotopic (kink [Mark.over 0, Mark.under 0] s) (kink [Mark.under 0, Mark.over 0] s) ∧
    Isotopic (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [])
      (overlap true false) ∧
    Isotopic braidB braidA ∧
    Isotopic (slide true 0 0 1 (ring true true false))
      (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [[]] []) :=
  ⟨Relation.EqvGen.rel _ _ (move_kink s),
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ move_r2.1),
    Relation.EqvGen.rel _ _ move_r3.2,
    Relation.EqvGen.trans _ _ _
      (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (by decide)))
      (Relation.EqvGen.rel _ _ move_r2.2.1)⟩

/-- A move keeps the tangle ends, the vertices with their signs, and the number of closed
components. -/
theorem skeleton_eq_of_move {d d' : Diagram Bool} (h : Move d d') :
    d'.ends = d.ends ∧ d'.vertices = d.vertices ∧ d'.loops.length = d.loops.length :=
  SKTG.skeleton_eq_of_move h

/-- Isotopic diagrams are equal, or both are plane diagrams; they have the same tangle ends,
the same vertices with the same signs, and equally many closed components. -/
theorem skeleton_eq_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') :
    (d = d' ∨ (IsDiagram d ∧ IsDiagram d')) ∧ d'.ends = d.ends ∧ d'.vertices = d.vertices ∧
      d'.loops.length = d.loops.length :=
  SKTG.skeleton_eq_of_isotopic h

/-- Isotopy keeps the skeleton: the strand is not isotopic to the bubble, the bubble is not
isotopic to the bubble with the opposite signs of its vertices, and a strand is not isotopic
to a strand next to a circle. A Gauss diagram that is not a plane diagram is isotopic to
itself only. -/
theorem not_isotopic_examples :
    ¬ Isotopic strand (bubble false true [] [] []) ∧
    ¬ Isotopic (bubble false true [] [] []) (bubble true false [] [] []) ∧
    ¬ Isotopic strand (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] []) ∧
    ∀ d, Isotopic (virtualTrefoil true true) d → d = virtualTrefoil true true := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun d h => ?_⟩
  · exact absurd (skeleton_eq_of_isotopic h).2.2.1 (by decide)
  · exact absurd (skeleton_eq_of_isotopic h).2.2.1 (by decide)
  · exact absurd (skeleton_eq_of_isotopic h).2.2.2 (by decide)
  · exact ((skeleton_eq_of_isotopic h).1.resolve_right
      fun e => not_isDiagram_virtualTrefoil true true e.1).symm

/-- The passages of a plane diagram are the two passages of each of its crossings. -/
theorem marks_perm {d : Diagram Bool} (h : IsDiagram d) :
    d.marks.Perm ((List.range d.chords.length).flatMap fun c => [Mark.over c, Mark.under c]) := by
  have e : d.marks.filter (fun x => x ≠ Mark.wen) = d.marks :=
    List.filter_eq_self.2 fun x hx => by simpa using fun e : x = Mark.wen => h.2.2.1 (e ▸ hx)
  exact e ▸ h.1.2

/-- The writhe of a diagram: the number of its positive crossings minus that of its negative
ones. -/
def writhe (d : Diagram Bool) : ℤ :=
  (d.chords.map fun s => if s then (1 : ℤ) else -1).sum

/-- The signs of the crossings, listed by their numbers. -/
theorem chords_eq_map_sgn (d : Diagram Bool) : d.chords = (crossings d).map (sgn d) := by
  refine List.ext_getElem (by simp [crossings]) fun i h1 h2 => ?_
  rw [List.getElem_map]
  simp only [crossings, List.getElem_range, sgn]
  exact (List.getD_eq_getElem _ _ h1).symm

/-- When two crossings of a plane diagram are removed, the writhe loses their signs. -/
theorem writhe_removeChords {d : Diagram Bool} (hd : IsDiagram d) {a b : ℕ}
    (ha : a ∈ crossings d) (hb : b ∈ crossings d) (hab : a ≠ b) :
    ((if sgn d a then (1 : ℤ) else -1) + (if sgn d b then (1 : ℤ) else -1)) +
      writhe (d.removeChords [a, b]) = writhe d := by
  have hn : (crossings d).Nodup := List.nodup_range
  have hz : d.chords.zipIdx = (crossings d).map fun c => (sgn d c, c) := by
    refine List.ext_getElem (by simp [crossings]) fun i h1 h2 => ?_
    have h : i < d.chords.length := by simpa using h1
    rw [List.getElem_zipIdx, List.getElem_map]
    simp only [crossings, List.getElem_range, sgn, zero_add]
    rw [List.getD_eq_getElem _ _ h]
  have hc : (d.removeChords [a, b]).chords = (((crossings d).erase a).erase b).map (sgn d) := by
    unfold Diagram.removeChords Diagram.compact
    change (d.chords.zipIdx.filter _).map Prod.fst = _
    rw [hz, List.filter_map, List.map_map, (hn.erase a).erase_eq_filter, hn.erase_eq_filter,
      List.filter_filter]
    refine congrArg (List.map _) (List.filter_congr fun c hc => ?_)
    rw [marks_filterWords]
    have hm : ∀ x ∈ [Mark.over c, Mark.under c], x ∈ d.marks := fun x hx =>
      (marks_perm hd).symm.subset (List.mem_flatMap.2 ⟨c, hc, hx⟩)
    have h3 : c < d.chords.length := List.mem_range.1 hc
    simp only [Function.comp_apply, List.mem_filter, List.mem_range, hm _ (List.mem_cons_self ..),
      hm _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)), true_and]
    change decide (¬(c < d.chords.length ∧ _)) = _
    have h1 : a < d.chords.length := List.mem_range.1 ha
    have h2 : b < d.chords.length := List.mem_range.1 hb
    by_cases e1 : c = a <;> by_cases e2 : c = b <;>
      simp [chord_over, chord_under, h1, h2, h3, e1, e2]
  have hb' : b ∈ (crossings d).erase a := (List.mem_erase_of_ne hab.symm).2 hb
  unfold writhe
  rw [hc, chords_eq_map_sgn d, List.map_map, List.map_map, ← List.sum_map_erase _ ha,
    ← List.sum_map_erase _ hb', add_assoc]
  rfl

/-- A move between diagrams without vertices keeps the writhe: the second move removes two
crossings of opposite signs, and the others keep the signs. -/
theorem writhe_of_move {d d' : Diagram Bool} (h : Move d d') (hv : d.vertices = []) :
    writhe d' = writhe d := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with h | ⟨a, ha, b, hb, rfl⟩ | ⟨c, -, -, rfl⟩ | ⟨a, ha, b, hb, hs, -, -, rfl⟩ |
    ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ | ⟨up, v, hv', -⟩
  · unfold writhe
    rw [h.2.2.2.1]
  · have hswap : ∀ i ∈ crossings d, Equiv.swap a b i ∈ crossings d := fun i hi => by
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    have hp : ((crossings d).map (Equiv.swap a b)).Perm (crossings d) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_range.map (Equiv.injective _))
        List.nodup_range).2 fun i => ⟨fun h => ?_, fun h =>
          List.mem_map.2 ⟨_, hswap i h, Equiv.swap_apply_self a b i⟩⟩
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
      exact hswap j hj
    have hc : (d.swapChords a b).chords = ((crossings d).map (Equiv.swap a b)).map (sgn d) := by
      change (List.range _).filterMap _ = _
      rw [List.map_map, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun i hi => ?_
      have hi' : Equiv.swap a b i < d.chords.length := List.mem_range.1 (hswap i hi)
      rw [← Equiv.swap_apply_def, List.getElem?_eq_getElem hi', Function.comp_apply,
        Function.comp_apply, sgn, List.getD_eq_getElem _ _ hi']
    unfold writhe
    rw [hc, chords_eq_map_sgn d, ((hp.map (sgn d)).map _).sum_eq]
  · rfl
  · have h := writhe_removeChords h1 ha hb fun e => hs (e ▸ rfl)
    cases ea : sgn d a <;> cases eb : sgn d b <;> simp_all
  · rfl
  · simp [hv] at hv'

/-- Isotopic diagrams without vertices have the same writhe, which is the framing of a knot. -/
theorem writhe_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') (hv : d.vertices = []) :
    writhe d' = writhe d := by
  induction h with
  | rel a b hab => exact writhe_of_move hab hv
  | refl a => rfl
  | symm a b hab ih => exact (ih ((skeleton_eq_of_isotopic hab).2.2.1.symm.trans hv)).symm
  | trans a b c hab _ ih₁ ih₂ =>
    exact (ih₂ ((skeleton_eq_of_isotopic hab).2.2.1.trans hv)).trans (ih₁ hv)

/-- A strand with two kinks, of signs `s` and `t`, the second inside the first. -/
def nestedKinks (s t : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1, Mark.under 1, Mark.under 0],
    End.tangle 1)] [] [s, t]

/-- Two nested kinks are removed by the second move exactly when they have opposite signs. -/
theorem move_nestedKinks (s t : Bool) :
    IsDiagram (nestedKinks s t) ∧ (Move (nestedKinks s t) strand ↔ s ≠ t) := by
  revert s t
  decide +kernel

/-- The graphs are framed, by an integer: a strand with one kink, with two kinks of one sign or
with a trefoil is not isotopic to the bare strand, and two kinks of opposite signs are not
isotopic to each other. -/
theorem not_isotopic_kink (s : Bool) :
    ¬ Isotopic (kink [Mark.over 0, Mark.under 0] s) strand ∧
    ¬ Isotopic (nestedKinks s s) strand ∧
    ¬ Isotopic (trefoil s s s) strand ∧
    ¬ Isotopic (kink [Mark.over 0, Mark.under 0] s) (kink [Mark.over 0, Mark.under 0] (!s)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    exact absurd (writhe_of_isotopic h rfl) (by clear h; revert s; decide)

/-- Isotopy keeps the framing: kinks of different signs are not isotopic. -/
theorem not_isotopic_kink_not (w w' : List Mark) (s : Bool) :
    ¬ Isotopic (kink w s) (kink w' (!s)) := fun h => by
  have e := writhe_of_isotopic h rfl
  cases s <;> exact absurd e (by simp [writhe, kink, Diagram.mk, Diagram.chords])

/-- Having the tricolourable word of a long knot is invariant under isotopy. -/
theorem isTricolourableKnot_iff_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') :
    IsTricolourableKnot d ↔ IsTricolourableKnot d' := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, -, h | h | h | h | h | h⟩ := hxy
    exacts [isTricolourableKnot_perm h.2.1 h.2.2.2.2.1
        (by simpa using congrArg List.length h.2.2.2.2.2),
      isTricolourableKnot_renumber h, isTricolourableKnot_moveR1s hx.1 hx.2.2.1 h,
      isTricolourableKnot_moveR2 hx.1 hx.2.2.1 h, isTricolourableKnot_moveR3 hx.1 hx.2.2.1 h, by
        obtain ⟨up, v, hv, l, c, -, -, rfl⟩ := h
        have hv' : x.vertices ≠ [] := by
          intro e
          simp [e] at hv
        have hy : ∀ u : Bool, (slide u v l c x).vertices = x.vertices := fun u => rfl
        exact iff_of_false (fun g => hv' g.2.2.1) fun g => hv' (hy up ▸ g.2.2.1)]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Isotopy tells knots of one framing apart: the long trefoil and the strand with three kinks
of the same signs are plane diagrams with the same signs of crossings, and they are not isotopic,
because one has a colouring by three colours with more than one colour and the other has not. -/
theorem not_isotopic_trefoil (s : Bool) :
    (IsDiagram (trefoil s s s) ∧ IsDiagram (threeKinks s) ∧
      (threeKinks s).chords = (trefoil s s s).chords ∧
      ((threeKinks s).skeleton : Diagram Unit) = (trefoil s s s).skeleton) ∧
    ¬ Isotopic (trefoil s s s) (threeKinks s) := by
  refine ⟨by revert s; decide, fun h => ?_⟩
  have h3 : IsTricolourableKnot (trefoil s s s) := by
    refine ⟨rfl, rfl, rfl, (fun k => (k : ZMod 3)), 0, ?_, 1, Or.inr (by clear h; revert s; decide),
      by decide⟩
    show IsColoured _ 0 [Mark.over 0, Mark.under 1, Mark.over 2, Mark.under 0, Mark.over 1,
      Mark.under 2]
    simp only [IsColoured, ofCrossings, chord_over, chord_under, Option.map_some,
      Option.getD_some, and_true]
    decide
  obtain ⟨-, -, -, f, x, hc, c, hm, hne⟩ := (isTricolourableKnot_iff_of_isotopic h).1 h3
  rw [show (threeKinks s).marks = [Mark.over 0, Mark.under 0, Mark.over 1, Mark.under 1,
    Mark.over 2, Mark.under 2] from rfl] at hc hm
  simp only [IsColoured, ofCrossings, chord_over, chord_under, Option.map_some,
    Option.getD_some, and_true] at hc
  obtain ⟨e0, e1, e2⟩ := hc
  have h1 : f 1 = x := by linear_combination -e1 + 2 * (-e0)
  have h2 : f 2 = x := by
    rw [← e0, h1] at e2
    linear_combination -e2
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 := by
    rcases hm with h | h <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at h <;>
      rcases h with h | h | h | h | h | h <;> cases h <;> simp
  rcases hc' with rfl | rfl | rfl
  exacts [hne e0.symm, hne h1, hne h2]

/-! ### The orientation switch -/

/-- On plane diagrams the operations with one input are the switches and unzips of Gauss
diagrams. -/
theorem unary_eq_gaussUnary {d : Diagram Bool} (hd : IsDiagram d) (i : Op₁) :
    unary i d = gaussUnary i d := by
  rcases i with (ε | k) | ε <;> exact if_pos hd

/-- The operations with one input act on the knotted graphs: they send a plane diagram to a plane
diagram, and isotopic diagrams to isotopic diagrams. -/
theorem unary_isotopic (i : Op₁) {d d' : Diagram Bool} (hd : IsDiagram d) (h : Isotopic d d') :
    IsDiagram (unary i d) ∧ Isotopic (unary i d) (unary i d') := by
  have hd' : IsDiagram d' := (skeleton_eq_of_isotopic h).1.elim (fun e => e ▸ hd) And.right
  rw [unary_eq_gaussUnary hd, unary_eq_gaussUnary hd']
  exact ⟨hd.gaussUnary i, h.gaussUnary i⟩

/-- The orientation switch reverses the edge. At a vertex where the edge is not distinguished
the sign changes: reversing an edge of the bubble changes both signs, reversing the edge
below the bubble changes none, and reversing the loop of the noose, which ends twice at its
vertex, changes the sign twice. -/
theorem switch_vertices :
    unary (Sum.inl (Sum.inl (End.leg 0 1))) (bubble false true [] [] []) =
      Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [] ∧
    unary (Sum.inl (Sum.inl (End.tangle 0))) (bubble false true [] [] []) =
      Diagram.mk 2 [false, true] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [] ∧
    unary (Sum.inl (Sum.inl (End.leg 0 1))) (looped : Diagram Bool) =
      Diagram.mk 1 [false] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 2, [], End.leg 0 1)] [] [] := by
  decide +kernel

/-- In the Gauss diagram the orientation switch changes the signs of the crossings of the
edge with other components and keeps the sign of a crossing of the edge with itself; the
passages on the edge are read backwards. -/
theorem switch_crossings (a : Bool) :
    unary (Sum.inl (Sum.inl (End.tangle 0))) (kink [Mark.over 0, Mark.under 0] a) =
      Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [a] ∧
    unary (Sum.inl (Sum.inl (End.tangle 1))) (hopf a a) =
      Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 1, Mark.over 0], End.tangle 0)]
        [[Mark.under 0, Mark.over 1]] [!a, !a] := by
  revert a
  decide +kernel

/-- The orientation switch of an edge, named by either of its ends, gives a plane diagram
again, for the edges of the bubble with a kinked edge, of two bubbles with a circle linked
to the middle edge, and of the right associator; and an end at which the diagram has no edge
leaves the diagram unchanged. -/
theorem switch_isDiagram :
    (∀ ε ∈ (bubble false true [Mark.over 0, Mark.under 0] [] [true]).skeletonEnds,
      IsDiagram (unary (Sum.inl (Sum.inl ε))
        (bubble false true [Mark.over 0, Mark.under 0] [] [true]))) ∧
    (∀ ε ∈ (twoBubbles [Mark.over 0, Mark.under 1] [true, true]
        [[Mark.under 0, Mark.over 1]]).skeletonEnds,
      IsDiagram (unary (Sum.inl (Sum.inl ε)) (twoBubbles [Mark.over 0, Mark.under 1] [true, true]
        [[Mark.under 0, Mark.over 1]]))) ∧
    (∀ ε ∈ (rebracket : Diagram Bool).skeletonEnds,
      IsDiagram (unary (Sum.inl (Sum.inl ε)) (rebracket : Diagram Bool))) ∧
    unary (Sum.inl (Sum.inl (End.leg 2 0))) (bubble false true [] [] []) =
      bubble false true [] [] [] := by
  have h : ∀ {d : Diagram Bool} {i : Op₁}, IsDiagram d → IsDiagram (unary i d) :=
    fun hd => (unary_isotopic _ hd (Relation.EqvGen.refl _)).1
  exact ⟨fun _ _ => h (by decide +kernel), fun _ _ => h (by decide +kernel),
    fun _ _ => h (by decide +kernel), by decide +kernel⟩

/-- Switching an edge twice gives the diagram back, up to the order in which the edges are
listed. -/
theorem switch_switch :
    (∀ ε ∈ (twoBubbles [Mark.over 0, Mark.under 1] [true, true]
        [[Mark.under 0, Mark.over 1]]).skeletonEnds,
      Relisted (unary (Sum.inl (Sum.inl ε)) (unary (Sum.inl (Sum.inl ε))
        (twoBubbles [Mark.over 0, Mark.under 1] [true, true] [[Mark.under 0, Mark.over 1]])))
        (twoBubbles [Mark.over 0, Mark.under 1] [true, true] [[Mark.under 0, Mark.over 1]])) ∧
    ∀ ε ∈ (looped : Diagram Bool).skeletonEnds,
      Relisted (unary (Sum.inl (Sum.inl ε)) (unary (Sum.inl (Sum.inl ε))
        (looped : Diagram Bool))) looped := by
  have h : ∀ {d : Diagram Bool} {i : Op₁}, IsDiagram d →
      unary i (unary i d) = gaussUnary i (gaussUnary i d) := fun hd => by
    rw [unary_eq_gaussUnary hd, unary_eq_gaussUnary (hd.gaussUnary _)]
  constructor <;> intro ε hε <;> rw [h (by decide +kernel)] <;> revert ε <;> decide +kernel

/-! ### The unzip -/

/-- Unzipping the edge between two bubbles, named by either of its ends, gives one bubble:
the two copies of the edge continue the edges next to it, the left one on the left. -/
theorem unzip_twoBubbles :
    unary (Sum.inr (End.leg 1 0)) (twoBubbles [] [] []) =
      Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [], End.leg 1 2),
        (End.leg 0 2, [], End.leg 1 1), (End.tangle 0, [], End.leg 0 0),
        (End.leg 1 0, [], End.tangle 1)] [] [] ∧
    unary (Sum.inr (End.leg 2 0)) (twoBubbles [] [] []) =
      unary (Sum.inr (End.leg 1 0)) (twoBubbles [] [] []) ∧
    Relisted (unary (Sum.inr (End.leg 1 0)) (twoBubbles [] [] [])) (bubble false true [] [] []) := by
  decide +kernel

/-- The unzip doubles the crossings on the edge: a kink becomes four crossings and a circle
linked once with the edge is linked once with each copy, and the results are plane diagrams,
for either sign. The two copies lie side by side: the circle meets the two copies one after
the other. -/
theorem unzip_crossings :
    (∀ s, IsDiagram (unary (Sum.inr (End.leg 1 0))
        (twoBubbles [Mark.over 0, Mark.under 0] [s] [])) ∧
      (unary (Sum.inr (End.leg 1 0)) (twoBubbles [Mark.over 0, Mark.under 0] [s] [])).chords =
        [s, s, s, s] ∧
      IsDiagram (unary (Sum.inr (End.leg 1 0))
        (twoBubbles [Mark.over 0, Mark.under 1] [s, s] [[Mark.under 0, Mark.over 1]]))) ∧
    unary (Sum.inr (End.leg 1 0))
        (twoBubbles [Mark.over 0, Mark.under 1] [true, true] [[Mark.under 0, Mark.over 1]]) =
      Diagram.mk 2 [false, true] 0
        [(End.leg 0 1, [Mark.over 0, Mark.under 1], End.leg 1 2),
          (End.leg 0 2, [Mark.over 2, Mark.under 3], End.leg 1 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)]
        [[Mark.under 0, Mark.under 2, Mark.over 3, Mark.over 1]] [true, true, true, true] := by
  have h : ∀ {d : Diagram Bool} {i : Op₁}, IsDiagram d → IsDiagram (unary i d) :=
    fun hd => (unary_isotopic _ hd (Relation.EqvGen.refl _)).1
  refine ⟨fun s => ⟨h ?_, ?_, h ?_⟩, ?_⟩
  · revert s
    decide +kernel
  · rw [unary_eq_gaussUnary (by revert s; decide +kernel)]
    revert s
    decide +kernel
  · revert s
    decide +kernel
  · decide +kernel

/-- An edge that starts at a negative vertex is doubled in the same way: the results are plane
diagrams, with four crossings for one. -/
theorem unzip_crossings_of_negative (s : Bool) :
    let d := (twoBubbles [Mark.over 0, Mark.under 0] [s] []).setVertices [true, false, true, false]
    let d' := (twoBubbles [Mark.over 0, Mark.under 1] [s, s]
      [[Mark.under 0, Mark.over 1]]).setVertices [true, false, true, false]
    IsDiagram (unary (Sum.inr (End.leg 1 0)) d) ∧
      (unary (Sum.inr (End.leg 1 0)) d).chords = [s, s, s, s] ∧
      IsDiagram (unary (Sum.inr (End.leg 1 0)) d') ∧
      (unary (Sum.inr (End.leg 1 0)) d').chords = [s, s, s, s] := by
  revert s
  decide +kernel

/-- The unzip needs an edge that is distinguished at both of its ends, two vertices of
opposite signs, with the other edges pointing towards its first vertex and away from its
second: the diagram is returned unchanged for an edge that ends at a tangle end, for an edge
that is not distinguished, when the two vertices have the same sign, and when an edge next
to it points the other way. -/
theorem unzip_not_defined :
    unary (Sum.inr (End.leg 0 0)) (twoBubbles [] [] []) = twoBubbles [] [] [] ∧
    unary (Sum.inr (End.leg 0 1)) (twoBubbles [] [] []) = twoBubbles [] [] [] ∧
    unary (Sum.inr (End.tangle 0)) (twoBubbles [] [] []) = twoBubbles [] [] [] ∧
    unary (Sum.inr (End.leg 1 0)) ((twoBubbles [] [] []).setVertices [false, true, true, true]) =
      (twoBubbles [] [] []).setVertices [false, true, true, true] ∧
    unary (Sum.inr (End.leg 1 0)) (Diagram.switch not (End.leg 0 1) (twoBubbles [] [] [])) =
      Diagram.switch not (End.leg 0 1) (twoBubbles [] [] []) := by
  decide +kernel

/-- The edge between the two bubbles can be unzipped from its first vertex to its second, and
in no other way: not from the second vertex to the first, not from a vertex to itself, not
when the two vertices have the same sign, positive or negative, and not when an edge next to
it is reversed, at its first vertex or at its second. -/
theorem unzippable_values :
    Unzippable 1 2 (twoBubbles [] [] []) ∧ ¬ Unzippable 2 1 (twoBubbles [] [] []) ∧
    ¬ Unzippable 1 1 (twoBubbles [] [] []) ∧
    ¬ Unzippable 1 2 ((twoBubbles [] [] []).setVertices [false, true, true, true]) ∧
    ¬ Unzippable 1 2 ((twoBubbles [] [] []).setVertices [false, false, false, true]) ∧
    ¬ Unzippable 1 2 (Diagram.switch not (End.leg 0 1) (twoBubbles [] [] [])) ∧
    ¬ Unzippable 1 2 (Diagram.switch not (End.leg 2 1) (twoBubbles [] [] [])) := by
  decide +kernel

/-- The copies of a passage when an edge is doubled, for a vertex of either sign: a passage
of another edge under the doubled edge at a positive crossing meets the near copy first for
a positive vertex and the far copy first for a negative one, which is the right copy both
times; at a negative crossing it is the other way round; a passage over the doubled edge
meets the copies in the opposite order; a passage through a crossing that is not on the
doubled edge stays single. -/
theorem doubleMark_values :
    doubleMark [true] true [Mark.over 0] false (Mark.under 0) = [Mark.under 0, Mark.under 1] ∧
    doubleMark [true] false [Mark.over 0] false (Mark.under 0) = [Mark.under 1, Mark.under 0] ∧
    doubleMark [false] true [Mark.over 0] false (Mark.under 0) = [Mark.under 1, Mark.under 0] ∧
    doubleMark [true] true [Mark.under 0] false (Mark.over 0) = [Mark.over 2, Mark.over 0] ∧
    doubleMark [true] false [Mark.under 0] false (Mark.over 0) = [Mark.over 0, Mark.over 2] ∧
    doubleMark [true] true [Mark.over 0] true (Mark.over 0) = [Mark.over 1] ∧
    doubleMark [true] true [Mark.under 0] true (Mark.under 0) = [Mark.under 2] ∧
    doubleMark [true, true] true [Mark.over 0] false (Mark.under 1) = [Mark.under 1] := by
  decide +kernel

/-- On an edge without wens the copies of a passage are those that the unzip of the
w-tangled foams makes. -/
theorem doubleMark_eq_unzipMark (signs : List Bool) (t : Bool) (w : List Mark) (far : Bool)
    (hw : Mark.wen ∉ w) (m : Mark) :
    doubleMark signs t w far m = unzipMark signs t w far m := by
  have h : ∀ p : Mark → Bool, wenCount (w.takeWhile p) = 0 := fun p =>
    List.count_eq_zero.2 fun hm => hw ((List.takeWhile_sublist p).subset hm)
  rcases m with (c | c) | _
  · simp [doubleMark, unzipMark, h, Mark.over, Mark.under]
  · simp [doubleMark, unzipMark, h, Mark.over, Mark.under]
  · rfl

/-- On an edge without wens the doubling of the edge is that of the w-tangled foams. -/
theorem doubleEdge_eq_doubled (v : ℕ) (w : List Mark) (d : Diagram Bool) (hw : Mark.wen ∉ w) :
    doubleEdge v w d = doubled v w d := by
  have h : ∀ far, doubleMark d.chords (d.vertices.getD v true) w far =
      unzipMark d.chords (d.vertices.getD v true) w far :=
    fun far => funext (doubleMark_eq_unzipMark _ _ _ _ hw)
  unfold doubleEdge doubled
  simp only [h]

/-- For an edge without wens that runs from the distinguished leg of `v` to that of `v'`, the
condition to unzip it is the one of the w-tangled foams, where the two vertices of an edge
without wens must be of different types. -/
theorem unzippable_iff_edgeUnzippable {σ : Type} (v v' : ℕ) (d : Diagram σ) (w : List Mark)
    (h : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.leg v' 0))
    (hw : Mark.wen ∉ w) : Unzippable v v' d ↔ EdgeUnzippable v v' d := by
  have hc : wenCount w % 2 = 0 := by
    rw [wenCount, List.count_eq_zero.2 hw]
  unfold Unzippable EdgeUnzippable
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h3, h4, h5, h6, w, h, iff_of_false h2 (by omega)⟩
  · rintro ⟨h1, h3, h4, h5, h6, w', hw', h7⟩
    rw [h] at hw'
    obtain rfl : w = w' := by simpa using hw'
    refine ⟨h1, fun h2 => ?_, h3, h4, h5, h6⟩
    have := h7.1 h2
    omega

/-- The orientation switch of its only edge leaves the virtual trefoil, which is a valid Gauss
diagram but not the diagram of a knotted graph, as it is, although the edge could be reversed
in the Gauss diagram. -/
theorem unary_outside :
    (virtualTrefoil true true).Valid ∧
    unary (Sum.inl (Sum.inl (End.tangle 0))) (virtualTrefoil true true) =
      virtualTrefoil true true ∧
    SKTG.switch (End.tangle 0) (virtualTrefoil true true) ≠ virtualTrefoil true true := by
  decide +kernel

/-- The operations with two inputs are the disjoint union, which is the juxtaposition of any
two diagrams with one end each, and, on the diagrams of knotted graphs, the insertion into an
edge or a closed component and the two stick-ons onto an edge or a closed component. -/
theorem binary_values (ε : End) (k : ℕ) (sg : Bool) (T S : Diagram Bool) :
    (T.ends = 1 → S.ends = 1 → binary (Sum.inr (Sum.inl ())) T S = juxt T S) ∧
    (IsDiagram T → IsDiagram S →
      binary (Sum.inl (Sum.inl ε)) T S = SKTG.insert ε T S ∧
      binary (Sum.inl (Sum.inr k)) T S = insertLoop k T S ∧
      binary (Sum.inr (Sum.inr (Sum.inl ε, sg))) T S = stick ε sg T S ∧
      binary (Sum.inr (Sum.inr (Sum.inr k, sg))) T S = stickLoop k sg T S) :=
  ⟨fun hT hS => if_pos ⟨hT, hS⟩,
    fun hT hS => ⟨if_pos ⟨hT, hS⟩, if_pos ⟨hT, hS⟩, if_pos ⟨hT, hS⟩, if_pos ⟨hT, hS⟩⟩⟩

/-- The orientation switch leaves the virtual trefoil, which is not a diagram of a knotted
graph, unchanged, although the reversal of its strand would change the Gauss diagram. -/
theorem unary_virtualTrefoil :
    unary (Sum.inl (Sum.inl (End.tangle 0))) (virtualTrefoil true true) = virtualTrefoil true true ∧
    SKTG.switch (End.tangle 0) (virtualTrefoil true true) ≠ virtualTrefoil true true := by
  decide +kernel

/-- An insertion or a stick-on returns its first input when one of the two is not a diagram
of a knotted graph. -/
theorem binary_of_not_isDiagram (j : Op₂) (T S : Diagram Bool) (hj : j ≠ Sum.inr (Sum.inl ()))
    (h : ¬ (IsDiagram T ∧ IsDiagram S)) : binary j T S = T := by
  rcases j with e | u | x
  · exact if_neg h
  · exact absurd rfl hj
  · exact if_neg h

/-- The virtual trefoil, which is not a diagram of a knotted graph, is not inserted into the
bare strand, although it is a tangle with two ends, and nothing is inserted into it; the
insertion of Gauss diagrams would change the first diagram in both cases. -/
theorem binary_virtualTrefoil :
    binary (Sum.inl (Sum.inl (End.tangle 0))) strand (virtualTrefoil true true) = strand ∧
    SKTG.insert (End.tangle 0) strand (virtualTrefoil true true) ≠ strand ∧
    binary (Sum.inl (Sum.inl (End.tangle 0))) (virtualTrefoil true true)
      (kink [Mark.over 0, Mark.under 0] true) = virtualTrefoil true true ∧
    SKTG.insert (End.tangle 0) (virtualTrefoil true true)
      (kink [Mark.over 0, Mark.under 0] true) ≠ virtualTrefoil true true := by
  decide +kernel

/-- On diagrams of knotted graphs the gluing of two diagrams is the operation with two inputs
of signed knotted trivalent graphs. -/
theorem glue_eq_binary (j : Op₂) {T S : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S) :
    glue j T S = binary j T S := by
  rcases j with e | u | x
  · exact (if_pos ⟨hT, hS⟩).symm
  · rfl
  · exact (if_pos ⟨hT, hS⟩).symm

/-- The gluing acts on the knotted graphs: plane diagrams are glued to a plane diagram, and
isotopic diagrams of the two inputs give isotopic diagrams of the result. -/
theorem glue_isotopic (j : Op₂) {T T' S S' : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S)
    (h : Isotopic T T') (h' : Isotopic S S') :
    IsDiagram (glue j T S) ∧ Isotopic (glue j T S) (glue j T' S') :=
  ⟨hT.glue hS j, h.glue hT hS h' j⟩

/-- Inputs that do not fit an insertion, a disjoint union or a stick-on leave the first input
unchanged, for diagrams with chords of any sort. -/
theorem glue_of_not_fits {σ : Type} (j : Op₂) (T S : Diagram σ) (h : ¬ Fits j T S) :
    glue j T S = T := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · change SKTG.insert ε T S = T
    unfold SKTG.insert
    cases hs : T.strandAt ε with
    | none => rfl
    | some s =>
      have hi : ¬ Insertable S := fun hi => h ⟨by rw [hs]; rfl, hi⟩
      simp only [if_neg hi]
  · change insertLoop k T S = T
    unfold insertLoop
    cases hs : T.loops[k]? with
    | none => rfl
    | some w =>
      have hi : ¬ Insertable S := fun hi =>
        h ⟨(List.getElem?_eq_some_iff.1 hs).1, hi⟩
      simp only [if_neg hi]
  · change union T S = T
    unfold union
    exact if_neg h
  · change stick ε sg T S = T
    unfold stick
    cases hs : T.strandAt ε with
    | none => rfl
    | some s =>
      have hi : ¬ S.ends = 1 := fun hi => h ⟨by rw [hs]; rfl, hi⟩
      simp only [if_neg hi]
  · change stickLoop k sg T S = T
    unfold stickLoop
    cases hs : T.loops[k]? with
    | none => rfl
    | some w =>
      have hi : ¬ S.ends = 1 := fun hi =>
        h ⟨(List.getElem?_eq_some_iff.1 hs).1, hi⟩
      simp only [if_neg hi]

/-- Inputs that do not fit an operation with two inputs leave the first input unchanged. -/
theorem binary_of_not_fits (j : Op₂) (T S : Diagram Bool) (h : ¬ Fits j T S) :
    binary j T S = T := by
  rcases j with e | u | x
  · change (if IsDiagram T ∧ IsDiagram S then glue (Sum.inl e) T S else T) = T
    split_ifs
    · exact glue_of_not_fits _ T S h
    · rfl
  · exact glue_of_not_fits (Sum.inr (Sum.inl u)) T S h
  · change (if IsDiagram T ∧ IsDiagram S then glue (Sum.inr (Sum.inr x)) T S else T) = T
    split_ifs
    · exact glue_of_not_fits _ T S h
    · rfl

/-- A kink inserted into an edge of the bubble: the passages of the kink stand on that edge,
and the result is a plane diagram. A bubble inserted into the edge below or above a bubble
gives two bubbles one after the other. -/
theorem insert_values :
    binary (Sum.inl (Sum.inl (End.leg 0 1))) (bubble false true [] [] [])
        (kink [Mark.over 0, Mark.under 0] true) =
      Diagram.mk 2 [false, true] 0 [(End.leg 0 1, [Mark.over 0, Mark.under 0], End.leg 1 2),
        (End.tangle 0, [], End.leg 0 0), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] [true] ∧
    Relisted (binary (Sum.inl (Sum.inl (End.leg 0 1))) (bubble false true [] [] [])
        (kink [Mark.over 0, Mark.under 0] true))
      (bubble false true [Mark.over 0, Mark.under 0] [] [true]) ∧
    binary (Sum.inl (Sum.inl (End.tangle 1))) (bubble false true [] [] [])
        (bubble false true [] [] []) =
      Diagram.mk 2 [false, true, false, true] 0 [(End.leg 3 0, [], End.tangle 1),
        (End.leg 1 0, [], End.leg 2 0), (End.tangle 0, [], End.leg 0 0),
        (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 2 1, [], End.leg 3 2), (End.leg 2 2, [], End.leg 3 1)] [] [] ∧
    Relisted (binary (Sum.inl (Sum.inl (End.tangle 1))) (bubble false true [] [] [])
        (bubble false true [] [] [])) (twoBubbles [] [] []) ∧
    IsDiagram (binary (Sum.inl (Sum.inl (End.tangle 0))) (bubble false true [] [] [])
      (bubble false true [] [] [])) := by
  decide +kernel

/-- The inserted tangle is put in along its own direction, whichever of its two ends its
edge starts from, and its crossings are numbered after those of the first tangle; a tangle
with one end cannot be inserted, and nothing is inserted at an end where there is no edge. -/
theorem insert_direction :
    binary (Sum.inl (Sum.inl (End.tangle 0))) (kink [Mark.over 0, Mark.under 0] true)
        (kink [Mark.under 0, Mark.over 0] false) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 1, Mark.over 1, Mark.over 0, Mark.under 0],
        End.tangle 1)] [] [true, false] ∧
    binary (Sum.inl (Sum.inl (End.tangle 0))) (kink [Mark.over 0, Mark.under 0] true)
        (unary (Sum.inl (Sum.inl (End.tangle 0))) (kink [Mark.under 0, Mark.over 0] false)) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 1, Mark.under 1, Mark.over 0, Mark.under 0],
        End.tangle 1)] [] [true, false] ∧
    binary (Sum.inl (Sum.inl (End.tangle 0))) strand (looped : Diagram Bool) = strand ∧
    binary (Sum.inl (Sum.inl (End.leg 0 0))) strand strand = strand := by
  decide +kernel

/-- A tangle with two ends cannot be inserted when an edge stops at both of them, or an edge starts
at both: such a tangle arises from the bubble by reversing the edge below or above it. The strand
into which it would be put is returned unchanged. -/
theorem insert_ends {ε : End} (h : ε = End.tangle 0 ∨ ε = End.tangle 1) :
    let S := unary (Sum.inl (Sum.inl ε)) (bubble false true [] [] [])
    IsDiagram S ∧ S.ends = 2 ∧ ¬ Fits (Sum.inl (Sum.inl (End.tangle 0))) strand S ∧
      binary (Sum.inl (Sum.inl (End.tangle 0))) strand S = strand := by
  rcases h with rfl | rfl <;>
    exact ⟨by decide +kernel, by decide +kernel, fun h => absurd h.2 (by decide +kernel),
      by decide +kernel⟩

/-- The disjoint union of two nooses is a tangle with two ends, the end of the first noose
first, and a plane diagram; the vertex of the first noose is numbered first, as the union
with a noose whose vertex is positive shows; a tangle with two ends has no disjoint union
with a noose. -/
theorem union_values :
    binary (Sum.inr (Sum.inl ())) (looped : Diagram Bool) looped =
      Diagram.mk 2 [false, false] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 1, [], End.leg 0 2), (End.leg 1 0, [], End.tangle 1),
        (End.leg 1 1, [], End.leg 1 2)] [] [] ∧
    IsDiagram (binary (Sum.inr (Sum.inl ())) (looped : Diagram Bool) looped) ∧
    (binary (Sum.inr (Sum.inl ())) (looped : Diagram Bool)
      (looped.setVertices [true])).vertices = [false, true] ∧
    binary (Sum.inr (Sum.inl ())) (looped : Diagram Bool) strand = looped ∧
    binary (Sum.inr (Sum.inl ())) strand (looped : Diagram Bool) = strand := by
  decide +kernel

/-- The two stick-ons of the noose onto the bare strand, at a new vertex, numbered last. The
strand runs through the new vertex, and the noose hangs at it from the right of the strand:
the three edges follow each other counterclockwise as the arriving half, the noose, the
leaving half. The distinguished edge is the leaving half at the positive vertex, as at a
vertex drawn `Y` along the strand, and the arriving half at the negative one, as at a vertex
drawn `λ`; it is never the stuck-on edge. Both results are plane diagrams. -/
theorem stick_values :
    binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) strand
        (looped : Diagram Bool) =
      Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1), (End.leg 0 0, [], End.leg 1 2),
        (End.leg 0 1, [], End.leg 0 2)] [] [] ∧
    binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), false))) strand
        (looped : Diagram Bool) =
      Diagram.mk 2 [false, false] 0 [(End.tangle 0, [], End.leg 1 0),
        (End.leg 1 2, [], End.tangle 1), (End.leg 0 0, [], End.leg 1 1),
        (End.leg 0 1, [], End.leg 0 2)] [] [] ∧
    ∀ sg, IsDiagram (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg))) strand
      (looped : Diagram Bool)) := by
  decide +kernel

/-- A tangle with two ends cannot be stuck on, and the new vertex stands at the start of the
edge, before its crossings. -/
theorem stick_side :
    binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) strand strand = strand ∧
    binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), false)))
        (kink [Mark.over 0, Mark.under 0] true)
        (looped : Diagram Bool) =
      Diagram.mk 2 [false, false] 0 [(End.tangle 0, [], End.leg 1 0),
        (End.leg 1 2, [Mark.over 0, Mark.under 0], End.tangle 1),
        (End.leg 0 0, [], End.leg 1 1), (End.leg 0 1, [], End.leg 0 2)] [] [true] := by
  decide +kernel

/-- A noose stuck on at a positive vertex makes a vertex at which two edges merge into the
distinguished one, as the pictorial convention for a positive vertex says: a bubble can be
inserted into the edge above it and that edge unzipped, which leaves the noose as a branch of
one of the strands of the bubble. At a negative vertex the edge below it is the one that can be
unzipped with a merge, and the edge above is not. -/
theorem stick_unzip :
    (unary (Sum.inr (End.leg 1 0)) (binary (Sum.inl (Sum.inl (End.tangle 1)))
        (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) strand looped)
        (bubble false true [] [] []))).vertices = [false, true] ∧
    IsDiagram (unary (Sum.inr (End.leg 1 0)) (binary (Sum.inl (Sum.inl (End.tangle 1)))
        (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) strand looped)
        (bubble false true [] [] []))) ∧
    (∀ l, unary (Sum.inr (End.leg 1 l)) (binary (Sum.inl (Sum.inl (End.tangle 1)))
        (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), false))) strand looped)
        (bubble false true [] [] [])) =
      binary (Sum.inl (Sum.inl (End.tangle 1)))
        (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), false))) strand looped)
        (bubble false true [] [] [])) := by
  decide +kernel

/-- The two stick-ons suffice up to orientation switches. The noose, or the reversed noose,
stuck onto the strand, or onto the reversed strand with both halves reversed afterwards, gives
eight different diagrams on the upward strand: all choices of the sign of the new vertex, of
the half of the strand that is distinguished and of the side of the noose, the stuck-on edge
pointing into the vertex, after reversing it where needed. -/
theorem stick_forms :
    ([true, false].flatMap fun sg =>
      [binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg))) strand looped,
        unary (Sum.inl (Sum.inl (End.leg 0 0)))
          (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg))) strand
            (unary (Sum.inl (Sum.inl (End.tangle 0))) looped)),
        unary (Sum.inl (Sum.inl (End.tangle 1))) (unary (Sum.inl (Sum.inl (End.tangle 0)))
          (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg)))
            (unary (Sum.inl (Sum.inl (End.tangle 0))) strand) looped)),
        unary (Sum.inl (Sum.inl (End.leg 0 0))) (unary (Sum.inl (Sum.inl (End.tangle 1)))
          (unary (Sum.inl (Sum.inl (End.tangle 0)))
            (binary (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg)))
              (unary (Sum.inl (Sum.inl (End.tangle 0))) strand)
              (unary (Sum.inl (Sum.inl (End.tangle 0))) looped))))]).Nodup := by
  decide +kernel

/-- An insertion fits only a tangle with two ends, and a disjoint union only two tangles with
one end. -/
theorem fits_values :
    ¬ Fits (Sum.inl (Sum.inl (End.tangle 0))) strand (looped : Diagram Bool) ∧
    Fits (Sum.inl (Sum.inl (End.tangle 0))) strand (kink [Mark.over 0, Mark.under 0] true) ∧
    Fits (Sum.inr (Sum.inl ())) (looped : Diagram Bool) looped ∧
    ¬ Fits (Sum.inr (Sum.inl ())) strand (looped : Diagram Bool) :=
  ⟨fun h => absurd h.2.1 (by decide),
    show (strand.strandAt (End.tangle 0)).isSome ∧
      Insertable (kink [Mark.over 0, Mark.under 0] true) by decide,
    show (looped : Diagram Bool).ends = 1 ∧ (looped : Diagram Bool).ends = 1 by decide,
    fun h => absurd h.1 (by decide)⟩

/-- The gluing itself, on diagrams in the plane: a kink put into the edge of a kink stands at
the start of that edge and its crossing is numbered after, two nooses side by side keep the
order of their vertices, and the positive stick-on makes a positive vertex whose distinguished
edge is the leaving half, which carries the crossing of the edge. -/
theorem glue_values :
    glue (Sum.inl (Sum.inl (End.tangle 0))) (kink [Mark.over 0, Mark.under 0] true)
        (kink [Mark.under 0, Mark.over 0] false) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 1, Mark.over 1, Mark.over 0, Mark.under 0],
        End.tangle 1)] [] [true, false] ∧
    glue (Sum.inr (Sum.inl ())) (looped : Diagram Bool) (looped.setVertices [true]) =
      Diagram.mk 2 [false, true] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 1, [], End.leg 0 2), (End.leg 1 0, [], End.tangle 1),
        (End.leg 1 1, [], End.leg 1 2)] [] [] ∧
    glue (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true)))
        (kink [Mark.over 0, Mark.under 0] false) (looped : Diagram Bool) =
      Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 1 1),
        (End.leg 1 0, [Mark.over 0, Mark.under 0], End.tangle 1),
        (End.leg 0 0, [], End.leg 1 2), (End.leg 0 1, [], End.leg 0 2)] [] [false] := by
  decide +kernel

/-! ### Closed components -/

/-- The same diagram written differently: the edges may be listed in another order and a
closed component may be read from another starting point, but the closed components keep
their order. The linked circle and the circle apart cannot be listed in the other order, and
the two lists are not related by a single move either. -/
theorem relisted_values :
    Relisted (bubble false true [] [] [])
      (Diagram.mk 2 [false, true] 0 [(End.leg 1 0, [], End.tangle 1),
        (End.leg 0 2, [], End.leg 1 1), (End.leg 0 1, [], End.leg 1 2),
        (End.tangle 0, [], End.leg 0 0)] [] []) ∧
    Relisted (hopf true true)
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.over 1, Mark.under 0]] [true, true]) ∧
    ¬ Relisted (hopf true true)
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.over 0, Mark.under 1]] [true, true]) ∧
    ¬ Relisted hopfApart
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1], []] [true, true]) ∧
    ¬ Move hopfApart
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1], []] [true, true]) := by
  decide +kernel

/-- Two diagrams that are the same diagram written differently are equal as diagrams on a
skeleton in the sense of the w-foams, where the closed components may also be listed in
another order: the linked circle and the circle apart, listed in the other order, give a
diagram that is equal on the skeleton and is not the same diagram written differently. -/
theorem same_of_relisted :
    (∀ d d' : Diagram Bool, Relisted d d' → Same d d') ∧
    Same hopfApart
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1], []] [true, true]) ∧
    ¬ Relisted hopfApart
      (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1], []] [true, true]) :=
  ⟨fun _ _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, List.Perm.of_eq h.2.2.2.2.2⟩,
    by decide, by decide⟩

/-- The closed components are numbered because the operations name them by their numbers: the
linked circle and the circle apart, listed in the two orders, are equal on the skeleton, but
after the switch of the component number `0`, and after a bubble is inserted into it, the two
results are no longer equal on the skeleton. A move that listed them in another order would
leave these operations with no value on the classes. -/
theorem loops_numbered :
    let other : Diagram Bool :=
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1], []] [true, true]
    Same hopfApart other ∧
    ¬ Same (unary (Sum.inl (Sum.inr 0)) hopfApart) (unary (Sum.inl (Sum.inr 0)) other) ∧
    ¬ Same (binary (Sum.inl (Sum.inr 0)) hopfApart (bubble false true [] [] []))
      (binary (Sum.inl (Sum.inr 0)) other (bubble false true [] [] [])) := by
  decide +kernel

/-- The numbers only name the vertices and the closed components: an exchange of two numbers keeps
the plane diagrams, and two diagrams are isotopic exactly when they are isotopic after the same
exchange in both. -/
theorem isotopic_exchange_iff (i : ℕ) (d d' : Diagram Bool) :
    (IsDiagram (exchangeVertices i d) ↔ IsDiagram d) ∧
    (IsDiagram (exchangeLoops i d) ↔ IsDiagram d) ∧
    (Isotopic (exchangeVertices i d) (exchangeVertices i d') ↔ Isotopic d d') ∧
    (Isotopic (exchangeLoops i d) (exchangeLoops i d') ↔ Isotopic d d') := by
  have hv := exchangeVertices_exchangeVertices (σ := Bool) i
  have hl := exchangeLoops_exchangeLoops (σ := Bool) i
  exact ⟨⟨fun h => hv d ▸ h.exchangeVertices i, fun h => h.exchangeVertices i⟩,
    ⟨fun h => hl d ▸ h.exchangeLoops i, fun h => h.exchangeLoops i⟩,
    ⟨fun h => hv d ▸ hv d' ▸ h.exchangeVertices i, fun h => h.exchangeVertices i⟩,
    ⟨fun h => hl d ▸ hl d' ▸ h.exchangeLoops i, fun h => h.exchangeLoops i⟩⟩

/-- The orientation switch of a closed component: the circle linked with the strand is read
backwards and its two crossings with the strand change sign, while a crossing of a circle
with itself keeps its sign. The result is a plane diagram, switching twice gives the diagram
back, and a number that names no closed component leaves the diagram unchanged. -/
theorem switchLoop_values (a : Bool) :
    unary (Sum.inl (Sum.inr 0)) (hopf a a) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.over 1, Mark.under 0]] [!a, !a] ∧
    IsDiagram (unary (Sum.inl (Sum.inr 0)) (hopf a a)) ∧
    unary (Sum.inl (Sum.inr 0)) (unary (Sum.inl (Sum.inr 0)) (hopf a a)) = hopf a a ∧
    unary (Sum.inl (Sum.inr 1)) (hopf a a) = hopf a a ∧
    unary (Sum.inl (Sum.inr 1)) hopfApart =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[], [Mark.over 1, Mark.under 0]] [false, false] ∧
    unary (Sum.inl (Sum.inr 0)) (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)]
        [[Mark.over 0, Mark.under 0]] [a]) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[Mark.under 0, Mark.over 0]] [a] := by
  revert a
  decide +kernel

/-- The insertion into a closed component. A kink inserted into a circle gives a circle with
a kink; inserted into the circle linked with the strand, it stands on that circle, which is
then listed first, and the result is a plane diagram. A bubble inserted into a circle gives a
closed graph with two vertices and three edges next to the strand and no closed component. -/
theorem insertLoop_values :
    binary (Sum.inl (Sum.inr 0)) (circles 1) (kink [Mark.over 0, Mark.under 0] true) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[Mark.over 0, Mark.under 0]]
        [true] ∧
    binary (Sum.inl (Sum.inr 1)) hopfApart (kink [Mark.over 0, Mark.under 0] false) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.under 0, Mark.over 1, Mark.over 2, Mark.under 2], []] [true, true, false] ∧
    IsDiagram (binary (Sum.inl (Sum.inr 1)) hopfApart
      (kink [Mark.over 0, Mark.under 0] false)) ∧
    binary (Sum.inl (Sum.inr 0)) (hopf true true) (bubble false true [] [] []) =
      Diagram.mk 2 [false, true] 0
        [(End.leg 1 0, [Mark.under 0, Mark.over 1], End.leg 0 0),
          (End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1),
          (End.leg 0 1, [], End.leg 1 2), (End.leg 0 2, [], End.leg 1 1)] [] [true, true] ∧
    IsDiagram (binary (Sum.inl (Sum.inr 0)) (hopf true true) (bubble false true [] [] [])) ∧
    binary (Sum.inl (Sum.inr 1)) (circles 1) (kink [Mark.over 0, Mark.under 0] true) =
      circles 1 ∧
    binary (Sum.inl (Sum.inr 0)) (circles 1) looped = circles 1 := by
  decide +kernel

/-- The two stick-ons onto a closed component: the circle becomes an edge from the new vertex
to itself, which leaves a positive vertex and arrives at a negative one at the distinguished
leg, and the noose hangs at the third leg. Both results are plane diagrams, also on the circle
linked with the strand; a tangle with two ends is not stuck on, and a number that names no
closed component changes nothing. -/
theorem stickLoop_values :
    binary (Sum.inr (Sum.inr (Sum.inr 0, true))) (circles 1) looped =
      Diagram.mk 2 [false, true] 0 [(End.leg 1 0, [], End.leg 1 1),
        (End.tangle 0, [], End.tangle 1), (End.leg 0 0, [], End.leg 1 2),
        (End.leg 0 1, [], End.leg 0 2)] [] [] ∧
    binary (Sum.inr (Sum.inr (Sum.inr 0, false))) (circles 1) looped =
      Diagram.mk 2 [false, false] 0 [(End.leg 1 2, [], End.leg 1 0),
        (End.tangle 0, [], End.tangle 1), (End.leg 0 0, [], End.leg 1 1),
        (End.leg 0 1, [], End.leg 0 2)] [] [] ∧
    (∀ sg, IsDiagram (binary (Sum.inr (Sum.inr (Sum.inr 0, sg))) (circles 1) looped)) ∧
    (∀ sg, IsDiagram (binary (Sum.inr (Sum.inr (Sum.inr 0, sg))) (hopf true true)
      looped)) ∧
    (binary (Sum.inr (Sum.inr (Sum.inr 0, true))) (hopf true true)
      looped).strands.head? =
        some (End.leg 1 0, [Mark.under 0, Mark.over 1], End.leg 1 1) ∧
    binary (Sum.inr (Sum.inr (Sum.inr 0, true))) (circles 1) strand = circles 1 ∧
    binary (Sum.inr (Sum.inr (Sum.inr 1, true))) (circles 1) looped = circles 1 := by
  decide +kernel

/-! ### The number of tangle ends -/

/-- The orientation switch keeps the tangle ends. -/
theorem ends_switch (ε : End) (d : Diagram Bool) : (SKTG.switch ε d).ends = d.ends := by
  unfold SKTG.switch switchWith
  cases h : d.strandAt ε with
  | none => rfl
  | some s =>
    change (Diagram.switch not ε d).ends = d.ends
    unfold Diagram.switch
    rw [h]
    rfl

/-- Joining the two copies of an unzipped edge to the edges next to it keeps the tangle
ends. -/
theorem ends_unzipWith (v v' : ℕ) (ww we : List Mark) (d : Diagram Bool) :
    (unzipWith v v' ww we d).ends = d.ends := by
  have e1 : ∀ (x : Diagram Bool) (vs : List Bool), (x.setVertices vs).ends = x.ends :=
    fun _ _ => rfl
  have e2 : ∀ (x : Diagram Bool) (f : End → End), (x.mapEnds f).ends = x.ends := fun _ _ => rfl
  have e3 : ∀ (x : Diagram Bool) (ss : List Strand), (x.setStrands ss).ends = x.ends :=
    fun _ _ => rfl
  unfold unzipWith
  cases h : d.strandFrom (End.leg v 0) with
  | none => rfl
  | some s => simp only [e1, e2, e3, ends_fuse]

/-- The unzip of the edge that starts at a vertex keeps the tangle ends. -/
theorem ends_unzipFrom (v : ℕ) (d : Diagram Bool) : (unzipFrom v d).ends = d.ends := by
  have e1 : ∀ x : Diagram Bool, x.compact.ends = x.ends := fun _ => rfl
  have e2 : ∀ w : List Mark, (doubleEdge v w d).1.ends = d.ends := fun _ => rfl
  unfold unzipFrom
  split
  · simp only [apply_ite Diagram.ends, e1, ends_unzipWith, e2, ite_self]
  · rfl

/-- The unzip keeps the tangle ends. -/
theorem ends_unzip (ε : End) (d : Diagram Bool) : (SKTG.unzip ε d).ends = d.ends := by
  unfold SKTG.unzip
  split
  · split_ifs
    · split
      · exact ends_unzipFrom _ _
      · split_ifs
        · exact ends_unzipFrom _ _
        · rfl
      · rfl
    · rfl
  · rfl

/-- The orientation switch of a closed component keeps the tangle ends. -/
theorem ends_switchLoop (k : ℕ) (d : Diagram Bool) : (switchLoop not k d).ends = d.ends := by
  unfold switchLoop
  cases d.loops[k]? <;> rfl

/-- An operation with one input keeps the tangle ends. -/
theorem ends_unary (i : Op₁) (d : Diagram Bool) : (unary i d).ends = d.ends := by
  unfold unary
  split_ifs
  · rcases i with (ε | k) | ε
    · exact ends_switch ε d
    · exact ends_switchLoop k d
    · exact ends_unzip ε d
  · rfl

/-- The number of tangle ends of the result of an insertion, a disjoint union or a stick-on:
two for the disjoint union of two tangles with one end, and that of the first input
otherwise. -/
theorem ends_glue {σ : Type} (j : Op₂) (T S : Diagram σ) :
    (glue j T S).ends =
      if j = Sum.inr (Sum.inl ()) ∧ T.ends = 1 ∧ S.ends = 1 then 2 else T.ends := by
  rcases j with (ε | k) | u | ⟨ε | k, sg⟩
  · rw [if_neg (by simp)]
    change (SKTG.insert ε T S).ends = T.ends
    unfold SKTG.insert
    cases hs : T.strandAt ε with
    | none => rfl
    | some s =>
      by_cases hi : Insertable S
      · simp only [if_pos hi]
        rfl
      · simp only [if_neg hi]
  · rw [if_neg (by simp)]
    change (insertLoop k T S).ends = T.ends
    unfold insertLoop
    cases hs : T.loops[k]? with
    | none => rfl
    | some w =>
      by_cases hi : Insertable S
      · simp only [if_pos hi]
        rfl
      · simp only [if_neg hi]
  · change (union T S).ends = _
    unfold union
    by_cases h : T.ends = 1 ∧ S.ends = 1
    · rw [if_pos h, if_pos ⟨rfl, h⟩]
      change T.ends + S.ends = 2
      rw [h.1, h.2]
    · rw [if_neg h, if_neg fun h' => h h'.2]
  · rw [if_neg (by simp)]
    change (stick ε sg T S).ends = T.ends
    unfold stick
    cases hs : T.strandAt ε with
    | none => rfl
    | some s =>
      by_cases hi : S.ends = 1
      · simp only [if_pos hi]
        rfl
      · simp only [if_neg hi]
  · rw [if_neg (by simp)]
    change (stickLoop k sg T S).ends = T.ends
    unfold stickLoop
    cases hs : T.loops[k]? with
    | none => rfl
    | some w =>
      by_cases hi : S.ends = 1
      · simp only [if_pos hi]
        rfl
      · simp only [if_neg hi]

/-- The number of tangle ends of the result of an operation with two inputs: two for the
disjoint union of two tangles with one end, and that of the first input otherwise, whether
or not the inputs are diagrams of knotted graphs. -/
theorem ends_binary (j : Op₂) (T S : Diagram Bool) :
    (binary j T S).ends =
      if j = Sum.inr (Sum.inl ()) ∧ T.ends = 1 ∧ S.ends = 1 then 2 else T.ends := by
  rcases j with e | u | x
  · have hP : ¬ ((Sum.inl e : Op₂) = Sum.inr (Sum.inl ()) ∧ T.ends = 1 ∧ S.ends = 1) :=
      fun h => Sum.inl_ne_inr h.1
    change (if IsDiagram T ∧ IsDiagram S then glue (Sum.inl e) T S else T).ends = _
    rw [apply_ite Diagram.ends, ends_glue]
    simp only [if_neg hP, ite_self]
  · exact ends_glue (Sum.inr (Sum.inl u)) T S
  · have hP : ¬ ((Sum.inr (Sum.inr x) : Op₂) = Sum.inr (Sum.inl ()) ∧ T.ends = 1 ∧
        S.ends = 1) :=
      fun h => Sum.inr_ne_inl (Sum.inr_injective h.1)
    change (if IsDiagram T ∧ IsDiagram S then glue (Sum.inr (Sum.inr x)) T S else T).ends = _
    rw [apply_ite Diagram.ends, ends_glue]
    simp only [if_neg hP, ite_self]

end SKTGSanity

end WFoamB

namespace Supplements.SKTGSanity

open WFoamB WFoamB.Diagram WFoamB.SKTG WFoamB.SKTGSanity

/-! ### Planarity and the moves -/

/-- The two ends of a tangle with two ends reach one region of the plane, the unbounded one: a
strand that crosses a circle once, so that the circle separates its two ends, is not a plane
diagram. A noose that hangs in a circle, with the end of its stem outside, is one, for either
sign of the crossing. -/
theorem isDiagram_ends (s : Bool) :
    ¬ IsDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 1)]
      [[Mark.under 0]] [s]) ∧
    IsDiagram (Diagram.mk 1 [false] 0 [(End.leg 0 0, [Mark.over 0], End.tangle 0),
      (End.leg 0 1, [], End.leg 0 2)] [[Mark.under 0]] [s]) := by
  revert s
  decide

/-- Planarity without a count of faces. A valid Gauss diagram with one or two tangle ends and
without caps and wens is a plane diagram exactly when the surface on which it is drawn has no
handles: every flow along its edges, with sum zero at every crossing, at every vertex and at the
tangle ends, is the difference of heights of the faces on the two sides of the edges. -/
theorem isDiagram_iff_heights {d : Diagram Bool} (hd : d.Valid) (hc : d.caps = 0)
    (hw : Mark.wen ∉ d.marks) (he : d.ends = 1 ∨ d.ends = 2) :
    IsDiagram d ↔ ∀ z, IsFlow d z → ∃ g, IsHeight d z g :=
  ⟨fun h => (planar_iff hd hc hw he).1 h.2.2.2.2,
    fun h => ⟨hd, hc, hw, he, (planar_iff hd hc hw he).2 h⟩⟩

/-- The Reidemeister moves lead from plane diagrams to plane diagrams: it is enough to ask for
the diagram before the move. -/
theorem move_iff {d d' : Diagram Bool} : Move d d' ↔ IsDiagram d ∧
    (Relisted d d' ∨ Renumber d d' ∨ MoveR1s d d' ∨ MoveR2 d d' ∨ MoveR3 d d' ∨ Slide d d') := by
  refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
  obtain ⟨h, h' | h' | h' | h' | h' | h'⟩ := h
  exacts [h.relisted h', h.renumber h', h.moveR1s h', h.moveR2 h', h.moveR3 h', h.slide h']

/-! ### The writhe -/

/-- The writhe of a diagram: the number of its positive crossings minus that of its negative
ones. -/
def writhe (d : Diagram Bool) : ℤ :=
  d.chords.count true - d.chords.count false

theorem filterMap_range_getElem? {α : Type*} (l : List α) :
    (List.range l.length).filterMap (fun i => l[i]?) = l := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    congr 1
    · refine Eq.trans (List.filterMap_congr fun i hi => ?_) ih
      rw [List.getElem?_append_left (List.mem_range.1 hi)]
    · simp

/-- A renumbering of the crossings keeps their signs. -/
theorem chords_swapChords_perm {d : Diagram Bool} {a b : ℕ} (ha : a < d.chords.length)
    (hb : b < d.chords.length) : (d.swapChords a b).chords.Perm d.chords := by
  have h1 : (d.swapChords a b).chords =
      ((List.range d.chords.length).map (Equiv.swap a b)).filterMap (fun i => d.chords[i]?) := by
    rw [List.filterMap_map]
    exact List.filterMap_congr fun i _ => by rw [Function.comp_apply, Equiv.swap_apply_def]
  have h2 : ((List.range d.chords.length).map (Equiv.swap a b)).Perm
      (List.range d.chords.length) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_range.map (Equiv.injective _))
      List.nodup_range).2 fun i => ?_
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
    · intro hi
      refine ⟨Equiv.swap a b i, ?_, Equiv.swap_apply_self a b i⟩
      rw [Equiv.swap_apply_def]
      split_ifs <;> assumption
  rw [h1]
  exact (h2.filterMap _).trans (List.Perm.of_eq (filterMap_range_getElem? _))

theorem map_fst_filter_zipIdx {α : Type*} (p : ℕ → Bool) (l : List α) :
    (l.zipIdx.filter fun x => p x.2).map Prod.fst =
      ((List.range l.length).filter p).filterMap (fun i => l[i]?) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.zipIdx_append,
      List.filter_append, List.filter_append, List.filterMap_append, List.map_append, ih]
    congr 1
    · refine List.filterMap_congr fun i hi => ?_
      rw [List.getElem?_append_left (List.mem_range.1 (List.mem_filter.1 hi).1)]
    · cases h : p l.length <;> simp [h]

/-- The crossings that are left when two crossings `a` and `b` are removed from a plane diagram. -/
theorem chords_removeChords_perm {d : Diagram Bool} (hd : IsDiagram d) {a b : ℕ}
    (ha : a < d.chords.length) (hb : b < d.chords.length) (hab : a ≠ b) :
    (sgn d a :: sgn d b :: (d.removeChords [a, b]).chords).Perm d.chords := by
  have h1 : (d.removeChords [a, b]).chords =
      ((List.range d.chords.length).filter fun c => decide (c ∉ [a, b])).filterMap
        (fun i => d.chords[i]?) := by
    rw [← map_fst_filter_zipIdx]
    refine congrArg (List.map Prod.fst) (List.filter_congr fun x hx => ?_)
    have hx' : x.2 < d.chords.length := by
      have := List.mem_zipIdx hx
      simpa using this.2.1
    have hm : Mark.over x.2 ∈ d.marks := (SKTG.marks_perm hd).symm.subset
      (List.mem_flatMap.2 ⟨x.2, List.mem_range.2 hx', List.mem_cons_self⟩)
    rw [decide_eq_decide, not_iff_not]
    have e := marks_filterWords (fun x => decide (∀ c ∈ [a, b], x.chord ≠ some c)) d
    constructor
    · intro h
      have h := of_decide_eq_true (List.mem_filter.1 h).2
      by_contra hc
      refine h.1 ?_
      rw [e]
      refine List.mem_filter.2 ⟨hm, decide_eq_true fun c hc' h' => hc ?_⟩
      rw [show x.2 = c from Option.some.inj h']
      exact hc'
    · intro h
      refine List.mem_filter.2 ⟨List.mem_range.2 hx', decide_eq_true ?_⟩
      rw [e]
      constructor <;> intro h' <;>
        exact of_decide_eq_true (List.mem_filter.1 h').2 x.2 h rfl
  have h2 : (a :: b :: (List.range d.chords.length).filter fun c => decide (c ∉ [a, b])).Perm
      (List.range d.chords.length) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).2 fun i => ?_
    · simp [hab, List.nodup_range.filter]
    · simp only [List.mem_cons, List.mem_filter, List.mem_range, decide_eq_true_eq,
        List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | rfl | h)
        exacts [ha, hb, h.1]
      · intro hi
        by_cases h : i = a
        · exact Or.inl h
        · by_cases h' : i = b
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr ⟨hi, by tauto⟩)
  have h3 := h2.filterMap fun i => d.chords[i]?
  rw [List.filterMap_cons, List.filterMap_cons, List.getElem?_eq_getElem ha,
    List.getElem?_eq_getElem hb] at h3
  have e : ∀ c, (hc : c < d.chords.length) → sgn d c = d.chords[c] := fun c hc => by
    unfold sgn
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some]
  rw [h1, e a ha, e b hb]
  exact h3.trans (List.Perm.of_eq (filterMap_range_getElem? _))

/-- A move between diagrams without vertices keeps the writhe: the second move removes two
crossings of opposite signs, and the others keep the signs. -/
theorem writhe_of_move {d d' : Diagram Bool} (h : Move d d') (hv : d.vertices = []) :
    writhe d' = writhe d := by
  obtain ⟨h1, -, h3⟩ := h
  rcases h3 with h | ⟨a, ha, b, hb, rfl⟩ | ⟨c, -, -, rfl⟩ | ⟨a, ha, b, hb, hs, -, -, rfl⟩ |
    ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ | ⟨up, v, hv', -⟩
  · unfold writhe
    rw [h.2.2.2.1]
  · unfold writhe
    have hp := chords_swapChords_perm (List.mem_range.1 ha) (List.mem_range.1 hb)
    rw [hp.count_eq, hp.count_eq]
  · rfl
  · have hp := chords_removeChords_perm h1 (List.mem_range.1 ha) (List.mem_range.1 hb)
      fun e => hs (e ▸ rfl)
    unfold writhe
    rw [← hp.count_eq true, ← hp.count_eq false]
    cases ha' : sgn d a <;> cases hb' : sgn d b <;> simp_all
  · rfl
  · simp [hv] at hv'

/-- Isotopic diagrams without vertices have the same writhe. -/
theorem writhe_of_isotopic {d d' : Diagram Bool} (h : Isotopic d d') (hv : d.vertices = []) :
    writhe d' = writhe d := by
  induction h with
  | rel a b hab => exact writhe_of_move hab hv
  | refl a => rfl
  | symm a b hab ih => exact (ih ((SKTG.skeleton_eq_of_isotopic hab).2.2.1.symm.trans hv)).symm
  | trans a b c hab _ ih₁ ih₂ =>
    exact (ih₂ ((SKTG.skeleton_eq_of_isotopic hab).2.2.1.trans hv)).trans (ih₁ hv)

/-- The graphs are framed: a kink is isotopic neither to the bare strand nor to a kink of the
opposite sign, and the trefoil is not isotopic to the bare strand. -/
theorem not_isotopic_of_writhe (s : Bool) (w : List Mark) :
    ¬ Isotopic (kink [Mark.over 0, Mark.under 0] s) strand ∧
    ¬ Isotopic (kink [Mark.over 0, Mark.under 0] s) (kink w (!s)) ∧
    ¬ Isotopic (trefoil s s s) strand := by
  have h : writhe strand ≠ writhe (kink [Mark.over 0, Mark.under 0] s) ∧
      writhe (kink w (!s)) ≠ writhe (kink [Mark.over 0, Mark.under 0] s) ∧
      writhe strand ≠ writhe (trefoil s s s) := by
    change ([].count true - [].count false : ℤ) ≠ [s].count true - [s].count false ∧
      ([!s].count true - [!s].count false : ℤ) ≠ [s].count true - [s].count false ∧
      ([].count true - [].count false : ℤ) ≠ [s, s, s].count true - [s, s, s].count false
    revert s
    decide
  exact ⟨fun g => h.1 (writhe_of_isotopic g rfl), fun g => h.2.1 (writhe_of_isotopic g rfl),
    fun g => h.2.2 (writhe_of_isotopic g rfl)⟩

/-! ### Laws of the operations -/

/-- The orientation switches and the unzips act on the knotted graphs: they make plane diagrams of
plane diagrams and isotopic diagrams of isotopic diagrams. -/
theorem unary_isotopic (i : Op₁) {d d' : Diagram Bool} (hd : IsDiagram d) (h : Isotopic d d') :
    IsDiagram (unary i d) ∧ Isotopic (unary i d) (unary i d') := by
  have e : ∀ {x}, IsDiagram x → unary i x = gaussUnary i x := fun hx => by
    rcases i with (ε | k) | ε
    exacts [if_pos hx, if_pos hx, if_pos hx]
  rw [e hd, e (h.isDiagram_iff.1 hd)]
  exact ⟨hd.gaussUnary i, h.gaussUnary i⟩

/-- An edge reversed twice at a leg of a vertex leaves the sign of that vertex. -/
theorem flipAt_flipAt (ε : End) (vs : List Bool) : flipAt ε (flipAt ε vs) = vs := by
  rcases ε with i | ⟨v, l⟩ | c
  · rfl
  · change (if l = 0 then (if l = 0 then vs else vs.modify v not)
      else (if l = 0 then vs else vs.modify v not).modify v not) = vs
    split_ifs
    · rfl
    · rw [List.modify_modify_eq, show not ∘ not = id from funext Bool.not_not, List.modify_id]
  · rfl

/-- A component with the word `w` reversed twice leaves the signs of the crossings. -/
theorem flip_flip (cs : List Bool) (w : List Mark) :
    ((cs.zipIdx.map fun a =>
        if Mark.over a.2 ∈ w ↔ Mark.under a.2 ∈ w then a.1 else !a.1).zipIdx.map fun a =>
      if Mark.over a.2 ∈ w.reverse ↔ Mark.under a.2 ∈ w.reverse then a.1 else !a.1) = cs := by
  refine List.ext_getElem (by simp) fun i _ _ => ?_
  by_cases hi : Mark.over i ∈ w ↔ Mark.under i ∈ w <;> simp [hi]

/-- The orientation switch of an edge or a closed component, made twice, gives the diagram
back. -/
theorem unary_unary_switch {d : Diagram Bool} (hd : IsDiagram d) (e : SKTG.Edge) :
    unary (Sum.inl e) (unary (Sum.inl e) d) = d := by
  have h : ∀ {x}, IsDiagram x → unary (Sum.inl e) x = gaussUnary (Sum.inl e) x := fun hx => by
    rcases e with ε | k
    exacts [if_pos hx, if_pos hx]
  rw [h hd, h (hd.gaussUnary _)]
  rcases e with ε | k
  · change switchWith not ε (switchWith not ε d) = d
    have h0 : ∀ {x : Diagram Bool}, x.strandAt ε = none → switchWith not ε x = x := fun hx => by
      unfold switchWith
      rw [hx]
    have h1 : ∀ {x : Diagram Bool} {s : Strand}, x.strandAt ε = some s → switchWith not ε x =
        Diagram.mk x.ends (flipAt s.2.2 (flipAt s.1 x.vertices)) x.caps
          (x.strands.map fun t => if t = s then (s.2.2, s.2.1.reverse, s.1) else t) x.loops
          (x.chords.zipIdx.map fun a =>
            if Mark.over a.2 ∈ s.2.1 ↔ Mark.under a.2 ∈ s.2.1 then a.1 else !a.1) := fun hx => by
      unfold switchWith Diagram.switch
      rw [hx]
      rfl
    cases hs : d.strandAt ε with
    | none => rw [h0 hs, h0 hs]
    | some s =>
      have hm : s ∈ d.strands := List.mem_of_find?_eq_some hs
      rw [h1 hs, h1 (s := (s.2.2, s.2.1.reverse, s.1))]
      · simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk, flipAt_flipAt]
        rw [flip_flip, List.map_map, List.map_congr_left (g := id), List.map_id]
        · exact mk_eta d
        · intro t ht
          by_cases hts : t = s
          · simp [hts]
          · simp only [Function.comp_apply, if_neg hts]
            refine if_neg fun e => hts ?_
            exact eq_of_at hd.1.1 ht hm (Or.inl (congrArg Prod.fst e)) (Or.inr rfl)
      · unfold strandAt at hs ⊢
        change (d.strands.map _).find? _ = _
        rw [List.find?_map, show ((fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) ∘ fun t =>
          if t = s then (s.2.2, s.2.1.reverse, s.1) else t) =
            fun t => decide (t.1 = ε ∨ t.2.2 = ε) from funext fun t => ?_, hs]
        · simp
        · by_cases ht : t = s
          · simp [ht, Bool.or_comm]
          · simp [ht]
  · change switchLoop not k (switchLoop not k d) = d
    have h1 : ∀ {x : Diagram Bool} {w : List Mark}, x.loops[k]? = some w → switchLoop not k x =
        Diagram.mk x.ends x.vertices x.caps x.strands (x.loops.set k w.reverse)
          (x.chords.zipIdx.map fun a =>
            if Mark.over a.2 ∈ w ↔ Mark.under a.2 ∈ w then a.1 else !a.1) := fun hx => by
      unfold switchLoop
      rw [hx]
      rfl
    cases hs : d.loops[k]? with
    | none =>
      have h0 : switchLoop not k d = d := by
        unfold switchLoop
        rw [hs]
      rw [h0, h0]
    | some w =>
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hs
      rw [h1 hs, h1 (w := d.loops[k].reverse) (by simp [hk])]
      simp only [ends_mk, vertices_mk, caps_mk, strands_mk, loops_mk, chords_mk]
      rw [flip_flip, List.set_set, List.reverse_reverse, List.set_getElem_self]
      exact mk_eta d

/-- A bare strand put into an edge changes nothing but the order in which the edges are listed. -/
theorem insert_strand {T : Diagram Bool} (hT : IsDiagram T) (ε : End) :
    Relisted (glue (Sum.inl (Sum.inl ε)) T strand) T := by
  change Relisted (SKTG.insert ε T strand) T
  cases hs : T.strandAt ε with
  | none =>
    unfold SKTG.insert
    rw [hs]
    exact ChordRel.relisted_refl T
  | some s =>
    have hm : s ∈ T.strands := List.mem_of_find?_eq_some hs
    have hn := ((cutsAt_cutEdge hT hm 0 0).juxt_facts hT.1 (by decide : strand.Valid)
      (by decide) (by decide)).1
    rw [insert_eq_plug hs (by decide)]
    change Relisted ((fuse (End.tangle (T.ends + 1)) (fuse (End.tangle (T.ends + 0))
      (juxt (cutEdge s 0 0 T) strand))).setEnds T.ends) T
    have hp : (juxt (cutEdge s 0 0 T) strand).strands.Perm
        ((s.1, [], End.tangle (T.ends + 0)) ::
          (End.tangle (0 + T.ends), [], End.tangle (1 + T.ends)) ::
          (End.tangle (T.ends + 1), s.2.1, s.2.2) :: T.strands.erase s) :=
      List.Perm.cons _ (List.perm_append_singleton _ (_ :: T.strands.erase s))
    have h1 := relisted_fuse_of_perm hn.1 hn.2 hp rfl (congrArg End.tangle (Nat.add_comm ..))
    have hn' := nodup_fuse (ε := End.tangle (T.ends + 0)) hn.1 hn.2
    have h2 := relisted_fuse_of_perm hn'.1 hn'.2 (ε := End.tangle (T.ends + 1))
      h1.2.2.2.2.1.symm (congrArg End.tangle (Nat.add_comm ..)) rfl
    refine ChordRel.relisted_trans (relisted_setEnds h2 T.ends) ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact (List.append_nil _).symm.trans h1.2.1
    · exact h1.2.2.1
    · exact (List.append_nil _).symm.trans h1.2.2.2.1
    · exact List.perm_cons_erase hm
    · exact (congrArg (fun L : List (List Mark) => L.map fun w => (w : Cycle Mark))
        (List.append_nil _).symm).trans h1.2.2.2.2.2

/-- A tangle may be put anywhere into an edge: after any number `m` of passages of the edge, the
result is isotopic to the insertion, which puts the tangle at the start of the edge. -/
theorem insert_anywhere {T S : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S)
    (h : Insertable S) {ε : End} {s : Strand} (hs : T.strandAt ε = some s) (m : ℕ) :
    let i := if S.isOut (End.tangle 0) then 1 else 0
    Isotopic (glue (Sum.inl (Sum.inl ε)) T S) (plug i (cutEdge s m i T) S) := by
  change Isotopic (SKTG.insert ε T S) _
  rw [insert_eq_plug hs h]
  exact (isotopic_plug_cutEdge hT hS h (List.mem_of_find?_eq_some hs) 0 m).2

/-- A tangle may be put anywhere into a closed component. -/
theorem insertLoop_anywhere {T S : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S)
    (h : Insertable S) {k : ℕ} (hk : k < T.loops.length) (m : ℕ) :
    let i := if S.isOut (End.tangle 0) then 1 else 0
    Isotopic (glue (Sum.inl (Sum.inr k)) T S) (plug i (cutLoop k m i T) S) := by
  change Isotopic (SKTG.insertLoop k T S) _
  rw [insertLoop_eq_plug hk h]
  exact (isotopic_plug_cutLoop hT hS h hk 0 m).2

/-- Sticking a tangle onto an edge or a closed component is inserting the tangle with two ends
that arises when it is stuck onto a bare strand. -/
theorem stick_eq_insert {T S : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S)
    (h1 : S.ends = 1) (e : SKTG.Edge) (sg : Bool) :
    Relisted (glue (Sum.inl e) T (glue (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg))) strand S))
      (glue (Sum.inr (Sum.inr (e, sg))) T S) := by
  rcases e with ε | k
  exacts [relisted_stick hT hS h1 sg ε, relisted_stickLoop hT hS h1 sg k]

/-- Forgetting the crossings commutes with the operations: the skeleton of the result is the
result of the operation on the skeleta. -/
theorem skeleton_operations (i : Op₁) (j : Op₂) {T : Diagram Bool} (hT : IsDiagram T)
    (S : Diagram Bool) :
    ((unary i T).skeleton : Diagram Unit) = graphUnary i T.skeleton ∧
    ((glue j T S).skeleton : Diagram Unit) = glue j T.skeleton S.skeleton := by
  have e : unary i T = gaussUnary i T := by
    rcases i with (ε | k) | ε
    exacts [if_pos hT, if_pos hT, if_pos hT]
  exact ⟨e ▸ skeleton_gaussUnary i hT.1.1, skeleton_glue j hT.1.1 S⟩

end Supplements.SKTGSanity
