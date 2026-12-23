import Canon.WFoam.SkeletonOperation

/-!
# Operations on diagrams of w-tangled foams

The operations of the circuit algebra of w-tangled foams of Bar-Natan and Dancso, *Finite type
invariants of w-knotted objects II*, Section 4, at the level of diagrams: the action of a
wiring diagram, the orientation switch of an edge, the unzip of an edge between two vertices,
the unzip of a capped edge, the deletion of a long strand and, for diagrams without wens,
wenjugation. A diagram is a Gauss diagram on a foam skeleton in the sense of
`WFoamB.Diagram`: every crossing is a signed chord from its over passage to its under
passage. Whether the operations pass to the classes of diagrams under the relations of
w-tangled foams is not considered here.

## Main definitions

* `WFoamB.DiagramOp`: the symbols of these operations.
* `WFoamB.foamOperation`: the partial operation on diagrams that a symbol stands for.
-/

namespace WFoamB

open Diagram

/-- The symbols of the operations on diagrams on foam skeleta, the same for diagrams of
w-tangled foams and for arrow diagrams: the wiring diagrams; four operations on one edge,
which is named by one of its two ends; and wenjugation, an operation on the whole diagram. -/
def DiagramOp : Type :=
  (Σ (ins : List (List Bool)) (out : List Bool), WiringDiagram ins out) ⊕
    (End ⊕ End ⊕ End) ⊕ (End ⊕ Unit)

/-- The symbol of the action of the wiring diagram `D`. -/
@[match_pattern] def DiagramOp.wire {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) : DiagramOp :=
  Sum.inl ⟨ins, out, D⟩

/-- The symbol of the orientation switch of the edge at the end `e`. -/
@[match_pattern] def DiagramOp.switch (e : End) : DiagramOp := Sum.inr (Sum.inl (Sum.inl e))

/-- The symbol of the unzip of the edge at `e`, an edge between the stems of two vertices. -/
@[match_pattern] def DiagramOp.unzip (e : End) : DiagramOp :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inl e)))

/-- The symbol of the unzip of the edge at `e`, an edge between the stem of a vertex and a
cap. -/
@[match_pattern] def DiagramOp.discUnzip (e : End) : DiagramOp :=
  Sum.inr (Sum.inl (Sum.inr (Sum.inr e)))

/-- The symbol of the deletion of the long strand at the end `e`. -/
@[match_pattern] def DiagramOp.delete (e : End) : DiagramOp := Sum.inr (Sum.inr (Sum.inl e))

/-- The symbol of wenjugation. -/
@[match_pattern] def DiagramOp.wenjugate : DiagramOp := Sum.inr (Sum.inr (Sum.inr ()))

/-- The **operations on w-tangled foams**, on diagrams. A diagram is a valid Gauss diagram on
a foam skeleton, its crossings being signed chords from the over passage to the under
passage. The value `foamOperation o l` is the result of the operation `o` on the list `l` of
diagrams, and there is no value when the operation is not defined on `l`. On the skeleton
each operation is the operation on skeleta of the same name, and wenjugation changes the type
of every vertex.

* `wire D` takes one diagram for each input of the wiring diagram `D`, with the directions of
  the ends of that input, and joins the ends of the edges as the wires of `D` say; crossings,
  caps, wens and vertices are kept.
* `switch e` reverses the edge at the end `e`; the passages stay over and under as they were,
  so the sign of a crossing changes when exactly one of its two passages is on this edge.
* `unzip e` applies where the unzip of skeleta applies to the skeleton. The edge is doubled,
  its two vertices are removed, and the two copies continue the inner and the outer edges. A
  crossing with another edge becomes two crossings of the same sign, one with each copy; a
  crossing of the edge with itself becomes four crossings of the same sign.
* `discUnzip e` applies where the unzip of a capped edge of skeleta applies to the skeleton.
  The edge is doubled in the same way, its vertex is removed, the two copies continue the
  inner and the outer edge, and each copy ends in a cap.
* `delete e` applies to an edge from a tangle end to a tangle end: the edge is removed with
  every crossing that has a passage on it.
* `wenjugate` applies to a diagram without wens and composes it with a wen at every tangle
  end (Definition 4.20 of the source). By the relations for wens, the wens move through the
  diagram and cancel in pairs; what remains is the diagram in which every crossing has changed
  its sign and every vertex its type, and this diagram is the value. No edge is reversed.

The first page cited has another operation under the name of wenjugation: it acts on one edge
`e`, reverses it and changes the sign of the crossings in which `e` passes under. This is the
operation `A_e` of the first edition of the source, which the authors gave up in their
corrigendum (p. 1), since it does not respect the relation R4. It is left out here.

See more: bar-natan-dancso-w-knotted-ii p.33
See more: bar-natan-dancso-w-knotted-ii p.1
See more: bar-natan-dancso-w-knotted-ii p.36
See more: bar-natan-dancso-w-knotted-ii p.46
Convention: on Gauss diagrams, not on classes; ends, vertices, caps, crossings are numbered, an edge is named by either end, so operations on one edge do not reach a closed component, which has no end; the order of passages across a doubled edge is that of `WFoamB.unzip`; wenjugation: Definition 4.20, not A_e. -/
def foamOperation : DiagramOp → List (Diagram Bool) → Option (Diagram Bool)
  | Sum.inl ⟨ins, _, D⟩, l =>
    if (∀ d ∈ l, d.Valid) ∧ l.map boundary = ins then some (act D l) else none
  | DiagramOp.switch e, [d] =>
    if d.Valid ∧ (d.strandAt e).isSome then some (switchEdge e d) else none
  | DiagramOp.unzip e, [d] =>
    if d.Valid ∧ (skeletonOperation (SkeletonOp.unzip e) [d.skeleton]).isSome then
      some (unzip e d)
    else none
  | DiagramOp.discUnzip e, [d] =>
    match cappedStem d e with
    | some (v, _, _) =>
      if d.Valid ∧ (skeletonOperation (SkeletonOp.discUnzip e) [d.skeleton]).isSome then
        some (discUnzip (End.leg v 0) d)
      else none
    | none => none
  | DiagramOp.delete e, [d] =>
    match d.strandAt e with
    | some (End.tangle _, _, End.tangle _) => if d.Valid then some (Diagram.delete e d) else none
    | _ => none
  | DiagramOp.wenjugate, [d] =>
    if d.Valid ∧ Mark.wen ∉ d.marks then some (wenjugate d) else none
  | _, _ => none

end WFoamB
