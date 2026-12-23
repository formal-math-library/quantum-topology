import Canon.WFoam.FoamOperation
import Canon.WFoam.TangledFoam
import Canon.Lemmas.WFoam.Valid
import Canon.Lemmas.WFoam.WenCancel

/-!
# Tests for the operations on diagrams of w-tangled foams

Each operation on concrete diagrams, with its value, and on diagrams on which it is not
defined: the signs of the crossings after an orientation switch and after wenjugation, the
two and the four crossings that an unzip makes of one, the crossings that a deletion removes.
The wenjugate of a diagram is what the relations of w-tangled foams make of the diagram with a
wen at every tangle end. Every operation gives a valid diagram, and on skeleta it is the
operation on skeleta of the same name.
-/

namespace WFoamB.FoamOperationSanity

open Diagram

/-! ### The diagrams and the wiring diagrams of the tests -/

/-- A strand with a kink of sign `s`: it passes over itself, the over passage first. -/
def kink (s : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)] [] [s]

/-- Three strands, from the ends `0`, `1`, `2` to the ends `3`, `4`, `5`: the first passes
over the second in the crossing `0` of sign `a`, and then the second passes over the third in
the crossing `1` of sign `b`. -/
def chain (a b : Bool) : Diagram Bool :=
  Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
    (End.tangle 1, [Mark.under 0, Mark.over 1], End.tangle 4),
    (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, b]

/-- A vertex of type `t` at which the outer and the inner edge come in from the ends `0` and
`1`, joined by its stem, with the word `x`, to a vertex of type `t'` from which the inner and
the outer edge leave to the ends `2` and `3`; beside them a strand with the word `y` from the
end `4` to the end `5`. The signs of the crossings are `signs`. -/
def stemFoam (t t' : Bool) (x y : List Mark) (signs : List Bool) : Diagram Bool :=
  Diagram.mk 6 [t, t'] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, x, End.leg 1 0), (End.leg 1 1, [], End.tangle 2),
    (End.leg 1 2, [], End.tangle 3), (End.tangle 4, y, End.tangle 5)] [] signs

/-- A vertex at which the outer and the inner edge come in from the ends `0` and `1`, whose
stem, with the word `x`, runs to a cap; beside it a strand with the word `y` from the end `2`
to the end `3`. The signs of the crossings are `signs`. -/
def cappedFoam (x y : List Mark) (signs : List Bool) : Diagram Bool :=
  Diagram.mk 4 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, x, End.cap 0), (End.tangle 2, y, End.tangle 3)] [] signs

/-- The diagram `cappedFoam` with the three edges at its vertex in the other direction: the
stem runs from the cap to the vertex, the inner and the outer edge leave to the ends. -/
def cappedFoamRev (x y : List Mark) (signs : List Bool) : Diagram Bool :=
  Diagram.mk 4 [true] 1 [(End.leg 0 2, [], End.tangle 0), (End.leg 0 1, [], End.tangle 1),
    (End.cap 0, x, End.leg 0 0), (End.tangle 2, y, End.tangle 3)] [] signs

/-- Two tangles on two strands, one after the other with a twist between them: the strands
that leave the first at its ends `2`, `3` enter the second at `1`, `0`. -/
def stack : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] 0 (by decide)

/-- A tangle on two strands followed by a strand and by a capped end: the strand that leaves
the first input at its end `2` runs through the second input to the output, the one that
leaves it at its end `3` runs into the third input. -/
def capWen : WiringDiagram [[false, false, true, true], [false, true], [false]]
    [false, false, true] :=
  WiringDiagram.ofList [3, 4, 8, 0, 1, 7, 9, 5, 2, 6] 0 (by decide)

/-- A merging vertex joined to a splitting vertex along their stems. -/
def joinStems : WiringDiagram [[false, false, true], [false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 9, 8, 0, 1, 7, 6, 3, 2] 0 (by decide)

/-- The diagram with one more wen at each of the two ends of the edge at the end `e`. -/
def wensAtEnds (e : End) (d : Diagram Bool) : Diagram Bool :=
  match d.strandAt e with
  | none => d
  | some s => d.setStrands
      (d.strands.map fun t => if t = s then (s.1, Mark.wen :: (s.2.1 ++ [Mark.wen]), s.2.2) else t)

/-- All these are valid diagrams, for all signs, and a diagram with a passage of a crossing
that it does not have is not. -/
theorem valid_examples :
    (∀ s, (kink s).Valid) ∧ (∀ a b, (chain a b).Valid) ∧
    (∀ s, (stemFoam true false [Mark.over 0] [Mark.under 0] [s]).Valid) ∧
    (∀ s, (cappedFoam [Mark.over 0] [Mark.under 0] [s]).Valid) ∧
    (∀ s, (cappedFoamRev [Mark.over 0] [Mark.under 0] [s]).Valid) ∧
    ¬ (stemFoam true false [Mark.over 0] [] []).Valid := by
  decide

/-! ### Wiring diagrams -/

/-- Two crossings wired one after the other with a twist: the strand that passes over in the
first crossing passes under in the second, and both crossings keep their signs. A crossing, a
wen and a cap wired together: the over strand of the crossing gets the wen, the under strand
ends in the cap. -/
theorem wire_values :
    foamOperation (DiagramOp.wire stack) [crossing true, crossing false] =
      some (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.over 1], End.tangle 2)] [] [true, false]) ∧
    foamOperation (DiagramOp.wire capWen) [crossing true, wen, cap] =
      some (Diagram.mk 3 [] 1 [(End.tangle 0, [Mark.over 0, Mark.wen], End.tangle 2),
        (End.tangle 1, [Mark.under 0], End.cap 0)] [] [true]) := by
  decide

/-- Two vertices wired along their stems stay two vertices, joined by one edge. -/
theorem wire_vertices :
    foamOperation (DiagramOp.wire joinStems) [vertex true, vertex false] =
      some (Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
        (End.leg 1 1, [], End.tangle 3), (End.leg 1 2, [], End.tangle 2)] [] []) := by
  decide

/-- A wiring diagram does not act: on fewer or more diagrams than it has inputs; on diagrams
whose ends do not have the directions of its inputs, as when two inputs are exchanged; on a
tuple that is not a valid diagram. -/
theorem wire_undefined :
    foamOperation (DiagramOp.wire stack) [crossing true] = none ∧
    foamOperation (DiagramOp.wire stack) [crossing true, crossing true, crossing true] = none ∧
    foamOperation (DiagramOp.wire capWen) [crossing true, cap, wen] = none ∧
    foamOperation (DiagramOp.wire joinStems) [vertex false, vertex true] = none ∧
    foamOperation (DiagramOp.wire stack) [crossing true,
      Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 1, [Mark.over 0], End.tangle 3)] [] [true]] = none := by
  decide

/-! ### The orientation switch -/

/-- The switch of one strand of a crossing reverses this strand and changes the sign, and the
over strand stays the over strand; so does the switch of the other strand. The switch of the
strand of a kink reverses it, so that the under passage comes first, and keeps the sign. The
edge is named by either of its ends. -/
theorem switch_values (s : Bool) :
    foamOperation (DiagramOp.switch (End.tangle 0)) [crossing s] =
      some (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [!s]) ∧
    foamOperation (DiagramOp.switch (End.tangle 3)) [crossing s] =
      some (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 3, [Mark.under 0], End.tangle 1)] [] [!s]) ∧
    foamOperation (DiagramOp.switch (End.tangle 0)) [kink s] =
      some (Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] []
        [s]) := by
  revert s
  decide

/-- In the chain of three strands the switch of the middle one changes both signs, the switch
of the third one only the sign of its crossing. The edge is named by either of its ends. -/
theorem switch_chain (a b : Bool) :
    foamOperation (DiagramOp.switch (End.tangle 1)) [chain a b] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 4, [Mark.over 1, Mark.under 0], End.tangle 1),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [!a, !b]) ∧
    foamOperation (DiagramOp.switch (End.tangle 4)) [chain a b] =
      foamOperation (DiagramOp.switch (End.tangle 1)) [chain a b] ∧
    foamOperation (DiagramOp.switch (End.tangle 2)) [chain a b] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.over 1], End.tangle 4),
        (End.tangle 5, [Mark.under 1], End.tangle 2)] [] [a, !b]) := by
  revert a b
  decide

/-- Two switches of one edge give the diagram back; there is no switch at an end that the
diagram does not have, nor of two diagrams. -/
theorem switch_switch (a b : Bool) :
    (foamOperation (DiagramOp.switch (End.tangle 1)) [chain a b]).bind
      (fun d => foamOperation (DiagramOp.switch (End.tangle 1)) [d]) = some (chain a b) ∧
    (foamOperation (DiagramOp.switch (End.tangle 0)) [kink a]).bind
      (fun d => foamOperation (DiagramOp.switch (End.tangle 0)) [d]) = some (kink a) ∧
    foamOperation (DiagramOp.switch (End.cap 0)) [chain a b] = none ∧
    foamOperation (DiagramOp.switch (End.tangle 6)) [chain a b] = none ∧
    foamOperation (DiagramOp.switch (End.tangle 0)) [kink a, kink b] = none := by
  revert a b
  decide

/-! ### The unzip of an edge between two vertices -/

/-- The stem between two vertices passes over a strand in one crossing of sign `s`. After
the unzip the two vertices are gone, the outer and the inner copy of the stem each pass over
the strand, and both crossings have the sign `s`; the strand meets the inner copy first when
`s` is positive and the outer copy first when it is negative. The edge is named by either of
its ends. -/
theorem unzip_values (s : Bool) :
    foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [Mark.over 0] [Mark.under 0] [s]] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 1], End.tangle 3),
        (End.tangle 1, [Mark.over 0], End.tangle 2),
        (End.tangle 4, if s then [Mark.under 0, Mark.under 1] else [Mark.under 1, Mark.under 0],
          End.tangle 5)] [] [s, s]) ∧
    foamOperation (DiagramOp.unzip (End.leg 1 0))
        [stemFoam true false [Mark.over 0] [Mark.under 0] [s]] =
      foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [Mark.over 0] [Mark.under 0] [s]] := by
  revert s
  decide

/-- The same with the strand passing over the stem: after the unzip it passes over both
copies, in two crossings of the sign `s`, and a crossing of the strand with itself is not
doubled. -/
theorem unzip_under (s : Bool) :
    foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [Mark.under 0] [Mark.over 0] [s]] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.under 1], End.tangle 3),
        (End.tangle 1, [Mark.under 0], End.tangle 2),
        (End.tangle 4, if s then [Mark.over 1, Mark.over 0] else [Mark.over 0, Mark.over 1],
          End.tangle 5)] [] [s, s]) ∧
    foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [] [Mark.over 0, Mark.under 0] [s]] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [], End.tangle 3), (End.tangle 1, [], End.tangle 2),
        (End.tangle 4, [Mark.over 0, Mark.under 0], End.tangle 5)] [] [s]) := by
  revert s
  decide

/-- A crossing of the stem with itself becomes four crossings of the same sign: each of the
two copies passes once over itself and once over the other copy. -/
theorem unzip_self_crossing :
    foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [Mark.over 0, Mark.under 0] [] [true]] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 3, Mark.over 1, Mark.under 2,
          Mark.under 3], End.tangle 3),
        (End.tangle 1, [Mark.over 2, Mark.over 0, Mark.under 0, Mark.under 1], End.tangle 2),
        (End.tangle 4, [], End.tangle 5)] [] [true, true, true, true]) ∧
    foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [Mark.over 0, Mark.under 0] [] [false]] =
      some (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 1, Mark.over 3, Mark.under 3,
          Mark.under 2], End.tangle 3),
        (End.tangle 1, [Mark.over 0, Mark.over 2, Mark.under 1, Mark.under 0], End.tangle 2),
        (End.tangle 4, [], End.tangle 5)] [] [false, false, false, false]) := by
  decide

/-- The unzip is not defined where the unzip of skeleta is not: for two vertices of one type,
for a stem with a wen, at an end of another edge, at an inner edge, on a capped stem; nor on
a tuple that is not a valid diagram. -/
theorem unzip_undefined :
    foamOperation (DiagramOp.unzip (End.leg 0 0))
      [stemFoam true true [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.unzip (End.leg 0 0))
      [stemFoam true false [Mark.over 0, Mark.wen] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.unzip (End.tangle 4))
      [stemFoam true false [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.unzip (End.leg 0 1))
      [stemFoam true false [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.unzip (End.leg 0 0))
      [cappedFoam [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.unzip (End.leg 0 0)) [stemFoam true false [Mark.over 0] [] []] =
      none := by
  decide

/-! ### The unzip of a capped edge -/

/-- The capped stem of a vertex passes over a strand in one crossing of sign `s`. After the
unzip the vertex is gone, the inner edge ends in the old cap and the outer edge in a new one,
each passes over the strand, and both crossings have the sign `s`. The edge is named by its
end at the vertex or by its cap. -/
theorem discUnzip_values (s : Bool) :
    foamOperation (DiagramOp.discUnzip (End.leg 0 0))
        [cappedFoam [Mark.over 0] [Mark.under 0] [s]] =
      some (Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 1], End.cap 1),
        (End.tangle 1, [Mark.over 0], End.cap 0),
        (End.tangle 2, if s then [Mark.under 0, Mark.under 1] else [Mark.under 1, Mark.under 0],
          End.tangle 3)] [] [s, s]) ∧
    foamOperation (DiagramOp.discUnzip (End.cap 0))
        [cappedFoam [Mark.over 0] [Mark.under 0] [s]] =
      foamOperation (DiagramOp.discUnzip (End.leg 0 0))
        [cappedFoam [Mark.over 0] [Mark.under 0] [s]] := by
  revert s
  decide

/-- With the three edges at the vertex in the other direction the unzip is defined as well:
the two new capped edges point away from their caps, as the inner and the outer edge did,
and the two crossings have the sign `s`. A crossing of the capped stem with itself becomes
four crossings of the same sign. -/
theorem discUnzip_reversed (s : Bool) :
    foamOperation (DiagramOp.discUnzip (End.cap 0))
        [cappedFoamRev [Mark.over 0] [Mark.under 0] [s]] =
      some (Diagram.mk 4 [] 2 [(End.cap 1, [Mark.over 1], End.tangle 0),
        (End.cap 0, [Mark.over 0], End.tangle 1),
        (End.tangle 2, if s then [Mark.under 1, Mark.under 0] else [Mark.under 0, Mark.under 1],
          End.tangle 3)] [] [s, s]) ∧
    (foamOperation (DiagramOp.discUnzip (End.cap 0))
        [cappedFoam [Mark.over 0, Mark.under 0] [] [s]]).map chords = some [s, s, s, s] ∧
    (foamOperation (DiagramOp.discUnzip (End.cap 0))
        [cappedFoam [Mark.over 0, Mark.under 0] [] [s]]).map caps = some 2 := by
  revert s
  decide

/-- The unzip of a capped edge is not defined: for a capped stem with a wen; at an end of
another edge; for a stem between two vertices; when the inner edge points the other way. -/
theorem discUnzip_undefined :
    foamOperation (DiagramOp.discUnzip (End.cap 0)) [cappedFoam [Mark.wen] [] []] = none ∧
    foamOperation (DiagramOp.discUnzip (End.tangle 2))
      [cappedFoam [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.discUnzip (End.leg 0 0))
      [stemFoam true false [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.discUnzip (End.cap 0))
      [switchEdge (End.tangle 1) (cappedFoam [Mark.over 0] [Mark.under 0] [true])] = none := by
  decide

/-! ### The deletion of a long strand -/

/-- Deleting a strand of the chain removes it with its crossings, and the other crossings
stay: without the first strand the crossing of sign `b` is left, without the middle strand
no crossing, without the third strand the crossing of sign `a`. The strand is named by
either of its ends, and a strand with a kink is deleted with its kink. -/
theorem delete_values (a b : Bool) :
    foamOperation (DiagramOp.delete (End.tangle 0)) [chain a b] = some (crossing b) ∧
    foamOperation (DiagramOp.delete (End.tangle 1)) [chain a b] =
      some (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []) ∧
    foamOperation (DiagramOp.delete (End.tangle 4)) [chain a b] =
      foamOperation (DiagramOp.delete (End.tangle 1)) [chain a b] ∧
    foamOperation (DiagramOp.delete (End.tangle 2)) [chain a b] = some (crossing a) ∧
    foamOperation (DiagramOp.delete (End.tangle 0)) [kink a] = some empty ∧
    foamOperation (DiagramOp.delete (End.tangle 4))
        [stemFoam true false [Mark.over 0] [Mark.under 0] [a]] =
      some (Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
        (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] []) := by
  revert a b
  decide

/-- An edge that ends at a vertex or at a cap is not a long strand and is not deleted. -/
theorem delete_undefined :
    foamOperation (DiagramOp.delete (End.tangle 0))
      [stemFoam true false [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.delete (End.leg 0 0))
      [stemFoam true false [Mark.over 0] [Mark.under 0] [true]] = none ∧
    foamOperation (DiagramOp.delete (End.tangle 0)) [cap] = none ∧
    foamOperation (DiagramOp.delete (End.cap 0)) [cap] = none ∧
    foamOperation (DiagramOp.delete (End.tangle 7)) [chain true true] = none := by
  decide

/-! ### Wenjugation -/

/-- Wenjugation changes the sign of a crossing, of a kink and of both crossings of the chain, and
the types of two vertices joined by their stems. The edges keep their directions and their
passages, and the cap is left as it is. -/
theorem wenjugate_values (a b : Bool) :
    foamOperation DiagramOp.wenjugate [crossing a] = some (crossing !a) ∧
    foamOperation DiagramOp.wenjugate [kink a] = some (kink !a) ∧
    foamOperation DiagramOp.wenjugate [chain a b] = some (chain (!a) !b) ∧
    foamOperation DiagramOp.wenjugate [stemFoam true false [Mark.over 0] [Mark.under 0] [a]] =
      some (stemFoam false true [Mark.over 0] [Mark.under 0] [!a]) ∧
    foamOperation DiagramOp.wenjugate [cap] = some cap := by
  revert a b
  decide

/-- Wenjugation is not defined on a diagram with a wen, whichever edge carries it, nor on two
diagrams, nor on a tuple that is not a valid diagram. -/
theorem wenjugate_undefined :
    foamOperation DiagramOp.wenjugate [wen] = none ∧
    foamOperation DiagramOp.wenjugate
      [stemFoam true false [Mark.over 0, Mark.wen] [Mark.under 0] [true]] = none ∧
    foamOperation DiagramOp.wenjugate [crossing true, crossing true] = none ∧
    foamOperation DiagramOp.wenjugate [stemFoam true false [Mark.over 0] [] []] = none := by
  decide

/-- Wenjugation is defined exactly on the valid diagrams without wens, and its value is the
wenjugate of the orientable w-tangled foams. -/
theorem wenjugate_eq_some_iff {d d' : Diagram Bool} :
    foamOperation DiagramOp.wenjugate [d] = some d' ↔
      (d.Valid ∧ Mark.wen ∉ d.marks) ∧ wenjugate d = d' := by
  have e : foamOperation DiagramOp.wenjugate [d] =
      if d.Valid ∧ Mark.wen ∉ d.marks then some (wenjugate d) else none := rfl
  rw [e, Option.ite_none_right_eq_some, Option.some.injEq]

/-- The wenjugate of a diagram has a wenjugate, the diagram itself. -/
theorem wenjugate_wenjugate {d d' : Diagram Bool}
    (h : foamOperation DiagramOp.wenjugate [d] = some d') :
    foamOperation DiagramOp.wenjugate [d'] = some d := by
  obtain ⟨⟨hd, hw⟩, rfl⟩ := wenjugate_eq_some_iff.1 h
  exact wenjugate_eq_some_iff.2
    ⟨⟨(valid_wenjugate d).2 hd, hw⟩, WFoamB.wenjugate_wenjugate d⟩

/-- **Definition 4.20** of the source: the wenjugate of a diagram is the diagram with a wen at
every tangle end. The two are joined by a chain of relations of w-tangled foams, each taken in
either direction. -/
theorem eqvGen_wenAtEnds {d d' : Diagram Bool}
    (h : foamOperation DiagramOp.wenjugate [d] = some d') :
    Relation.EqvGen WRel d.wenAtEnds d' := by
  obtain ⟨⟨hd, hw⟩, rfl⟩ := wenjugate_eq_some_iff.1 h
  have e : d.wenAtEnds = twist (potOf true [] []) d := by
    refine ext_of rfl ?_ rfl ?_ rfl rfl
    · change d.vertices = twistTypes (potOf true [] []) d.vertices
      refine List.ext_getElem (by rw [length_twistTypes]) fun i h1 h2 => ?_
      rw [getElem_twistTypes _ _ h1, potOf_leg]
      simp
    · refine List.map_congr_left fun s _ => ?_
      have hat : ∀ ε : End, ε.isTangle = potOf true [] [] ε := fun ε => by
        rcases ε with i | ⟨v, l⟩ | k <;> rfl
      rw [hat, hat]
  rw [e]
  exact eqvGen_twist_wenjugate hd hw

/-- A wen at each end of one edge, step by step, on the middle strand of the chain. The first
wen is pushed past the under passage, which changes nothing, and past the over passage, which
changes the sign of that crossing; then the two wens stand together and cancel. Each step is a
relation of w-tangled foams (FR, FR, W²). The strand keeps its direction, and the crossing in
which it passes under keeps its sign. -/
theorem wens_on_one_edge (a b : Bool) :
    wensAtEnds (End.tangle 1) (chain a b) =
      Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.wen, Mark.under 0, Mark.over 1, Mark.wen], End.tangle 4),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, b] ∧
    WRel (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.wen, Mark.under 0, Mark.over 1, Mark.wen], End.tangle 4),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, b])
      (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.wen, Mark.over 1, Mark.wen], End.tangle 4),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, b]) ∧
    WRel (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.wen, Mark.over 1, Mark.wen], End.tangle 4),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, b])
      (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.over 1, Mark.wen, Mark.wen], End.tangle 4),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, !b]) ∧
    WRel (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.over 1, Mark.wen, Mark.wen], End.tangle 4),
        (End.tangle 2, [Mark.under 1], End.tangle 5)] [] [a, !b])
      (chain a !b) := by
  revert a b
  decide

/-! ### The operations on the skeleton -/

/-- The skeleton of a wenjugated diagram is the skeleton of the diagram with the type of every
vertex changed. -/
theorem skeleton_wenjugate (d : Diagram Bool) :
    ((wenjugate d).skeleton : Diagram Empty) =
      (d.skeleton : Diagram Empty).setVertices (d.vertices.map not) :=
  rfl

/-- On the skeleton each operation is the operation on skeleta of its name, here on the diagrams
of the tests; wenjugation changes the types of the vertices. A wiring diagram acts on the
skeleta as on the diagrams. -/
theorem skeleton_values (s : Bool) :
    (foamOperation (DiagramOp.switch (End.tangle 1)) [chain s true]).map skeleton =
      skeletonOperation (SkeletonOp.switch (End.tangle 1)) [(chain s true).skeleton] ∧
    (foamOperation DiagramOp.wenjugate
        [stemFoam true false [Mark.over 0] [Mark.under 0] [s]]).map skeleton =
      some ((stemFoam false true [] [] []).skeleton : Diagram Empty) ∧
    (foamOperation (DiagramOp.delete (End.tangle 1)) [chain s true]).map skeleton =
      skeletonOperation (SkeletonOp.delete (End.tangle 1)) [(chain s true).skeleton] ∧
    (foamOperation (DiagramOp.unzip (End.leg 0 0))
        [stemFoam true false [Mark.over 0, Mark.under 0] [] [s]]).map skeleton =
      skeletonOperation (SkeletonOp.unzip (End.leg 0 0))
        [(stemFoam true false [Mark.over 0, Mark.under 0] [] [s]).skeleton] ∧
    (foamOperation (DiagramOp.discUnzip (End.cap 0))
        [cappedFoam [Mark.over 0] [Mark.under 0] [s]]).map skeleton =
      skeletonOperation (SkeletonOp.discUnzip (End.cap 0))
        [(cappedFoam [Mark.over 0] [Mark.under 0] [s]).skeleton] ∧
    (foamOperation (DiagramOp.discUnzip (End.cap 0))
        [cappedFoamRev [Mark.over 0] [Mark.under 0] [s]]).map skeleton =
      skeletonOperation (SkeletonOp.discUnzip (End.cap 0))
        [(cappedFoamRev [Mark.over 0] [Mark.under 0] [s]).skeleton] ∧
    (foamOperation (DiagramOp.wire capWen) [crossing s, wen, cap]).map skeleton =
      some (act capWen [(crossing s).skeleton, wen, cap] : Diagram Empty) := by
  revert s
  decide

/-! ### Every operation gives a valid diagram -/

/-- The disjoint union of valid diagrams is valid. -/
theorem valid_juxtAll {l : List (Diagram Bool)} (h : ∀ d ∈ l, d.Valid) : (juxtAll l).Valid := by
  induction l with
  | nil => exact valid_empty
  | cons a l ih =>
    exact (h a List.mem_cons_self).juxt (ih fun d hd => h d (List.mem_cons_of_mem _ hd))

/-- Every operation gives a valid diagram. -/
theorem valid_of_foamOperation {o : DiagramOp} {l : List (Diagram Bool)} {d : Diagram Bool}
    (h : foamOperation o l = some d) : d.Valid := by
  unfold foamOperation at h
  split at h
  · split_ifs at h with hv
    cases h
    exact (valid_juxtAll hv.1).rewire _
  · split_ifs at h with hv
    cases h
    exact (valid_switchEdge _ _).2 hv.1
  · split_ifs at h with hv
    cases h
    exact valid_unzip hv.1 _
  · split at h
    · split_ifs at h with hv
      cases h
      exact valid_discUnzip hv.1 _
    · cases h
  · split at h
    · split_ifs at h with hv
      cases h
      exact hv.delete _
    · cases h
  · split_ifs at h with hv
    cases h
    exact (valid_wenjugate _).2 hv.1
  · cases h

end WFoamB.FoamOperationSanity
