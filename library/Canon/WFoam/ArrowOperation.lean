import Canon.WFoam.ArrowDiagram
import Canon.WFoam.FoamOperation

/-!
# Operations on arrow diagrams on foam skeleta

The operations that Bar-Natan and Dancso use on the spaces of arrow diagrams on the skeleta of
w-tangled foams in *Finite type invariants of w-knotted objects II*, Section 4.3.2, before
any relation is imposed: on the free module spanned by the arrow diagrams, the action of a
wiring diagram, the orientation switch of an edge, the unzip of an edge between two vertices,
the unzip of a capped edge and the deletion of a long strand, and the wenjugation of Section
4.6. An arrow diagram on a foam skeleton is a `WFoamB.Diagram Unit`: the chords are the arrows,
`Mark.over a` is the tail and `Mark.under a` the head of the arrow `a`. An edge with ends is
named by one of its ends. A closed component is named by its number, and is switched and
deleted by operations of its own. Wenjugation acts on the whole diagram: the adjoint of a
single edge, which an earlier version of the source had, does not respect the relation of
arrow diagrams at a vertex, and its authors have withdrawn it. Whether the other operations
pass to the quotient by the relations of arrow diagrams is not considered here.

## Main definitions

* `WFoamB.ArrowOp.lifts`: the ways to lift the arrow ends on an edge to its two copies.
* `WFoamB.arrowTerms`: the signed sum of arrow diagrams that an operation makes of a list of
  arrow diagrams, for the wiring diagrams, the operations on an edge with ends and wenjugation.
* `WFoamB.ArrowOp.loopTerms`: the same for the operations on a closed component.
* `WFoamB.ArrowOp.extend`: the extension of a rule on lists of diagrams to lists of formal
  combinations, linear in every entry.
* `WFoamB.arrowOperation`: the operations on formal combinations of arrow diagrams.
-/

namespace WFoamB

open Diagram

/-- The ways to lift the arrow ends on an edge to the two copies of the edge. For the word
`x` of the arrow ends on the edge, these are the pairs of the word of the ends lifted to the
first copy and the word of the ends lifted to the second copy, each in the order of `x`: two
lifts for every end, so `2 ^ m` pairs for `m` ends. -/
def ArrowOp.lifts : List Mark → List (List Mark × List Mark)
  | [] => [([], [])]
  | m :: x => (lifts x).flatMap fun p => [(m :: p.1, p.2), (p.1, m :: p.2)]

/-- The number of arrow ends, heads and tails together, among the marks of an edge: the
marks other than wens. -/
def ArrowOp.endCount (x : List Mark) : ℕ :=
  x.countP fun m => m ≠ Mark.wen

/-- The signed sum of arrow diagrams, given as the list of its terms with their signs, that
the operation `o` makes of the list `l` of arrow diagrams; there is no value when the
operation is not defined on `l`. The operations on one edge take one valid diagram, and the
edge is named by one of its two ends; wenjugation takes one valid diagram.

* A wiring diagram takes one valid diagram for each of its inputs, with the directions of
  the ends of that input, and gives one diagram with the sign `1`.
* The orientation switch gives the diagram with the edge reversed, with the sign `-1` to the
  number of arrow ends on the edge.
* The unzip applies where the unzip of skeleta applies to the skeleton, to an edge from the
  stem of a vertex `v` to the stem of a vertex `w`. It gives one diagram, with the sign `1`,
  for each lift of the arrow ends on the edge to its two copies, the first copy joining the
  inner edges of `v` and `w` and the second their outer edges.
* The unzip of a capped edge applies where that of skeleta applies to the skeleton, and
  gives one diagram, with the sign `1`, for each lift of the arrow ends on the edge to its
  two copies, the first continuing the inner and the second the outer edge of the vertex.
  When the edge runs from the cap to the vertex, the three edges at the vertex are reversed,
  the unzip is done, and the two copies are reversed back.
* The deletion applies to an edge from a tangle end to a tangle end: it gives no term when an
  arrow end lies on the edge, and otherwise the diagram without the edge, with the sign `1`.
* Wenjugation gives the diagram with the same arrows on the skeleton in which every vertex has
  changed its type, with the sign `-1` to the number of all arrow tails of the diagram. -/
def arrowTerms : DiagramOp → List (Diagram Unit) → Option (List (ℤ × Diagram Unit))
  | Sum.inl ⟨ins, _, W⟩, l =>
    if (∀ d ∈ l, d.Valid) ∧ l.map boundary = ins then some [(1, act W l)] else none
  | DiagramOp.switch e, [d] =>
    match d.strandAt e with
    | some (_, x, _) =>
      if d.Valid then some [((-1) ^ ArrowOp.endCount x, d.switch id e)] else none
    | none => none
  | DiagramOp.unzip e, [d] =>
    match d.strandAt e with
    | some (End.leg v _, x, End.leg w _) =>
      if d.Valid ∧ (skeletonOperation (SkeletonOp.unzip e) [d.skeleton]).isSome then
        some ((ArrowOp.lifts x).map fun p => (1, edgeUnzipWith v w p.1 p.2 d))
      else none
    | _ => none
  | DiagramOp.discUnzip e, [d] =>
    if d.Valid ∧ (skeletonOperation (SkeletonOp.discUnzip e) [d.skeleton]).isSome then
      match d.strandAt e with
      | some (End.leg v _, x, End.cap c) =>
        some ((ArrowOp.lifts x).map fun p => (1, discUnzipWith v c p.1 p.2 d))
      | some (End.cap c, x, End.leg v _) =>
        some ((ArrowOp.lifts x).map fun p =>
          (1, switch id (End.cap d.caps) (switch id (End.cap c)
            (discUnzipWith v c p.1.reverse p.2.reverse
              (switch id (End.leg v 2) (switch id (End.leg v 1) (switch id (End.leg v 0) d)))))))
      | _ => none
    else none
  | DiagramOp.delete e, [d] =>
    match d.strandAt e with
    | some (End.tangle _, x, End.tangle _) =>
      if d.Valid then
        some (if ArrowOp.endCount x = 0 then [(1, Diagram.delete e d)] else [])
      else none
    | _ => none
  | DiagramOp.wenjugate, [d] => if d.Valid then some (ArrowOp.wenjugate d) else none
  | _, _ => none

/-- The symbols of the operations on one closed component of an arrow diagram: a closed
component has no end, and is named by its number. -/
def ArrowOp.LoopOp : Type := ℕ ⊕ ℕ

/-- The symbol of the orientation switch of the closed component number `i`. -/
@[match_pattern] def ArrowOp.LoopOp.switch (i : ℕ) : ArrowOp.LoopOp := Sum.inl i

/-- The symbol of the deletion of the closed component number `i`. -/
@[match_pattern] def ArrowOp.LoopOp.delete (i : ℕ) : ArrowOp.LoopOp := Sum.inr i

/-- The signed sum of arrow diagrams, given as the list of its terms with their signs, that
an operation on the closed component number `i` makes of a valid arrow diagram; there is no
value on a diagram without this component or on a list that is not one valid diagram.

* The orientation switch gives the diagram with the word of the component read backwards,
  with the sign `-1` to the number of arrow ends on the component.
* The deletion gives no term when an arrow end lies on the component, and otherwise the
  diagram without the component, with the sign `1`. -/
def ArrowOp.loopTerms : ArrowOp.LoopOp → List (Diagram Unit) → Option (List (ℤ × Diagram Unit))
  | ArrowOp.LoopOp.switch i, [d] =>
    match d.loops[i]? with
    | some x =>
      if d.Valid then
        some [((-1) ^ ArrowOp.endCount x, d.setLoops (d.loops.set i x.reverse))]
      else none
    | none => none
  | ArrowOp.LoopOp.delete i, [d] =>
    match d.loops[i]? with
    | some x =>
      if d.Valid then
        some (if ArrowOp.endCount x = 0 then [(1, d.setLoops (d.loops.eraseIdx i))] else [])
      else none
    | none => none
  | _, _ => none

/-- The extension of a rule `f`, which gives a formal combination of arrow diagrams for every
list of arrow diagrams, to lists of formal combinations, linear in every entry: the value at
`[x₁, …, xₙ]` is the sum, over the diagrams `d₁, …, dₙ` with coefficients `c₁, …, cₙ` in
`x₁, …, xₙ`, of `c₁ ⋯ cₙ` times `f [d₁, …, dₙ]`. -/
noncomputable def ArrowOp.extend (K : Type*) [Field K] :
    (List (Diagram Unit) → (Diagram Unit →₀ K)) → List (Diagram Unit →₀ K) → (Diagram Unit →₀ K)
  | f, [] => f []
  | f, x :: xs => x.sum fun d c => c • ArrowOp.extend K (fun l => f (d :: l)) xs

/-- The **operations on arrow diagrams** on foam skeleta, on the free module spanned by the
arrow diagrams, before any relation between arrow diagrams is imposed. An arrow diagram is a
valid diagram whose chords are arrows, each with a tail and a head on the edges of a foam
skeleton. The value `arrowOperation K o [x₁, …, xₙ]` is the result of the operation `o` on
the formal combinations `x₁, …, xₙ` of arrow diagrams with coefficients in the field `K`. Each
operation is given on arrow diagrams and extended linearly in every entry; a list of
diagrams on which the operation is not defined is sent to `0`. The operations on one edge
`e` and wenjugation take one entry. An edge with ends is named by one of its ends, in the
symbols `Sum.inl o`; a closed component is named by its number, in the symbols `Sum.inr o` of
its orientation switch and its deletion.

* `wire D` takes one entry for each input of the wiring diagram `D`; arrow diagrams with the
  ends of the inputs are sent to the diagram in which the ends of the edges are joined as the
  wires of `D` say, with the same arrows, and no sign.
* The orientation switch of `e` sends a diagram to the diagram with `e` reversed, times `-1`
  to the number of arrow ends, heads and tails, on `e`.
* `unzip e` applies where the unzip of skeleta applies to the skeleton: a diagram with `m`
  arrow ends on `e` is sent to the sum of the `2 ^ m` diagrams on the unzipped skeleton in
  which every one of these ends lies on one of the two copies of `e`.
* `discUnzip e` applies where the unzip of a capped edge of skeleta applies to the skeleton,
  and sends a diagram to the same sum over the two copies of the capped edge.
* The deletion applies to a long strand `e`, an edge from a tangle end to a tangle end, and
  to a closed component `e`: a diagram with an arrow end on `e` is sent to `0`, and any
  other diagram to the diagram without `e`.
* `wenjugate` sends a diagram to the same arrows on the skeleton in which every vertex has
  changed its type, times `-1` to the number of all arrow tails of the diagram. The first page
  cited counts the tails on one edge `e` instead, and keeps the skeleton. That rule is no
  operation on the spaces of arrow diagrams: the three terms of the relation VI at a vertex
  would get different signs. The paper has the wenjugation of whole diagrams (p. 47), and a wen
  on each of its three edges changes the type of a vertex (p. 36). There the skeleta have no
  wens; here they may carry some.

See more: standard textbooks
See more: bar-natan-dancso-w-knotted-ii p.39
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: one free module on all skeleta, an operation being zero where it is not defined; any field; an edge is named by either end, a closed component by its number; the tail of arrow c is the mark over c; deletion: of long strands and closed components; wenjugation: of the whole diagram, not of one edge. -/
noncomputable def arrowOperation (K : Type*) [Field K] (o : DiagramOp ⊕ ArrowOp.LoopOp) :
    List (Diagram Unit →₀ K) → (Diagram Unit →₀ K) :=
  ArrowOp.extend K fun l =>
    ((Sum.elim arrowTerms ArrowOp.loopTerms o l).map (ArrowRel.formalSum K)).getD 0

end WFoamB
