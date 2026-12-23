import Canon.WFoam.Foam
import Canon.Lemmas.WFoam.CongParity
import Canon.Lemmas.WFoam.FlowPairingCong
import Canon.Lemmas.WFoam.UnwenCircuit
import Canon.Lemmas.WFoam.Numbering.Symmetry
import Canon.Lemmas.WFoam.PartialOperations
import Canon.Lemmas.WFoam.Renumber
import Canon.Lemmas.WFoam.RenumberRigid
import Canon.Lemmas.WFoam.SameOps
import Canon.Lemmas.WFoam.SkeletonWens
import Canon.Lemmas.WFoam.Symbol.AugSpan
import Canon.Lemmas.WFoam.UnzipRenumber
import Canon.Lemmas.WFoam.WenCancel
import Canon.Lemmas.WFoam.WenjugationNatural
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Tactic

/-!
# Tests for w-tangled foams

Gauss diagrams of foams and the action of wiring diagrams on them; each relation in an
instance, and moves that are not relations; the unzips on concrete foams; the circuit algebras
`wTF` and `wTFo`: generators, values of operations, skeleta, and foams that differ because
their numbers of tangle ends differ modulo two, because their edges differ in their wen
parities, or, on one skeleton, because a pairing of flows modulo two differs on their crossings;
wenjugation as the natural extension of Definition 4.20 from the generators; the kinds as
diagrams without crossings up to W², CW and TV (`skeleton_mk_eq_iff`), and for `wTFo` up to
equality on a skeleton only (`oSkeleton_mk_eq_iff`); Proposition 4.22 for the circuit algebra of
the relations, on skeleta in which every component has a tangle end
(`incl_injective_of_relations`), and a closed foam for which the statement, as we formalise it, fails in Lean (`incl_not_injective`). The
vertices and
caps of a diagram carry numbers, by which the operations name the edges, and which make no
difference otherwise: a change of numbering is a symmetry of the presentation and of
the classes of `wTF` (`class_swapVertices`, `class_swapCaps`, `class_unzip_renumbered`), every
renumbering of every foam, closed components included, is a bijection of objects that commutes
with the operations (`renumberObj_bijective`, `renumberObjO_bijective`), and a
foam whose vertices and caps are joined to tangle ends occurs once in each kind; related
diagrams have their unzips and deletions defined in the same places (`defined_wRel`).
-/

namespace WFoamB.FoamSanity

open Diagram

/-! ### Ends, marks and valid diagrams -/

/-- Ends of different sorts or numbers are different; the tail of a chord, its head and a wen
are different marks, and the first two have the chord as their chord. -/
theorem ends_marks_ne : End.tangle 0 ≠ End.cap 0 ∧ End.tangle 0 ≠ End.leg 0 0 ∧
    End.cap 0 ≠ End.leg 0 0 ∧ End.tangle 0 ≠ End.tangle 1 ∧ End.leg 0 1 ≠ End.leg 1 1 ∧
    End.cap 0 ≠ End.cap 1 ∧ Mark.over 0 ≠ Mark.under 0 ∧ Mark.over 0 ≠ Mark.wen ∧
    Mark.under 0 ≠ Mark.wen ∧ Mark.over 0 ≠ Mark.over 1 ∧ (Mark.over 3).chord = some 3 ∧
    (Mark.under 5).chord = some 5 ∧ Mark.wen.chord = none := by
  decide

/-! ### Diagrams that represent objects of `wTF` -/

/-- One object as the input of an operation with one input. -/
def single {β : skeletonSig.Kind} (x : wTF.Obj β) : ∀ i : Fin [β].length, wTF.Obj ([β].get i)
  | ⟨0, _⟩ => x

/-- Two objects as the inputs of an operation with two inputs. -/
def pair {β₁ β₂ : skeletonSig.Kind} (x : wTF.Obj β₁) (y : wTF.Obj β₂) :
    ∀ i : Fin [β₁, β₂].length, wTF.Obj ([β₁, β₂].get i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- The diagrams that represent an object of `wTF`: the object is their class. -/
def Rep {β : skeletonSig.Kind} (x : wTF.Obj β) : Type :=
  {d : Diagram Bool // x.1 = Quot.mk _ d}

/-- The index, among the generators, of the vertex of type `t` with the directions in which
it is drawn: for `true` the inner and the outer edge point towards the vertex and the stem
away from it, for `false` the stem points towards the vertex and the two edges away. -/
def drawn (t : Bool) : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit :=
  Sum.inl (Sum.inr (Sum.inl (t, t, !t, !t)))

/-- The diagram of a generator of `wTF` represents it. -/
def genRep (g : (Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) ⊕ Unit) : Rep (wTF.gen g).2 :=
  ⟨foamGen g, rfl⟩

/-- The diagram of the crossing of sign `s` represents this generator of `wTF`. -/
def crossingRep (s : Bool) : Rep (wTF.gen (Sum.inl (Sum.inl s))).2 :=
  genRep _

/-- The value of the operation of `wTF` given by a wiring diagram with one input is represented
by its action, as an operation on valid diagrams, on a diagram of the input. -/
def Rep.act₁ {b out : List Bool} (D : WiringDiagram [b] out) {β : skeletonSig.Kind}
    {x : wTF.Obj β} (r : Rep x) : Rep (wTF.op (Sum.inl (⟨_, _, D⟩, [β])) (single x)) :=
  ⟨properOp (rewire D) (properJuxt r.1 empty),
    congrArg (fun a => FoamClass.rewire D (FoamClass.juxtAll [a])) r.2⟩

/-- The value of the operation of `wTF` given by a wiring diagram with two inputs is represented
by its action, as an operation on valid diagrams, on the disjoint union of diagrams of the
inputs. -/
def Rep.act₂ {b₁ b₂ out : List Bool} (D : WiringDiagram [b₁, b₂] out)
    {β₁ β₂ : skeletonSig.Kind} {x : wTF.Obj β₁} {y : wTF.Obj β₂} (r : Rep x) (s : Rep y) :
    Rep (wTF.op (Sum.inl (⟨_, _, D⟩, [β₁, β₂])) (pair x y)) :=
  ⟨properOp (rewire D) (properJuxt r.1 (properJuxt s.1 empty)),
    congrArg₂ (fun a b => FoamClass.rewire D (FoamClass.juxtAll [a, b])) r.2 s.2⟩

/-- The value of an auxiliary operation of `wTF` is represented by its action, as an operation
on valid diagrams, on a diagram of the input. -/
def Rep.aux (i : End ⊕ End ⊕ End) {β : skeletonSig.Kind} {x : wTF.Obj β} (r : Rep x) :
    Rep (wTF.op (Sum.inr (i, β)) (single x)) :=
  ⟨properOp (foamAux i) r.1, congrArg (FoamClass.aux i) r.2⟩

/-- The diagrams of the generators of `wTF` are valid, and so is the empty diagram. -/
theorem valid_generators : (∀ g, (genRep g).1.Valid) ∧ (empty : Diagram Bool).Valid := by
  decide

/-- The diagrams of the generators: the strands of a crossing enter at the ends `0`, `1` and
leave at `2`, `3`; the vertex named `true` has two incoming ends and one outgoing end, the one
named `false` one and two; the edge of a cap enters; the crossings have the signs `true` and
`false`, and the last generator has a wen. -/
theorem boundary_generators :
    (crossingRep true).1.boundary = [false, false, true, true] ∧
    (genRep (drawn true)).1.boundary = [false, false, true] ∧
    (genRep (drawn false)).1.boundary = [false, true, true] ∧
    (genRep (Sum.inl (Sum.inr (Sum.inr ())))).1.boundary = [false] ∧
    (genRep (Sum.inr ())).1.boundary = [false, true] ∧
    (crossingRep true).1.chords = [true] ∧
    (crossingRep false).1.chords = [false] ∧
    (genRep (Sum.inr ())).1.marks = [Mark.wen] ∧
    (genRep (Sum.inl (Sum.inr (Sum.inr ())))).1.caps = 1 := by
  decide

/-! ### Valid diagrams and disjoint unions -/

/-- The long trefoil: one strand that passes the three positive crossings in the order
over `0`, under `1`, over `2`, under `0`, over `1`, under `2`. -/
def trefoil : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1, Mark.over 2, Mark.under 0,
    Mark.over 1, Mark.under 2], End.tangle 1)] [] [true, true, true]

/-- A foam with two vertices: an edge splits and merges again, and a strand passes under one of
the two branches; there is also a capped edge with a wen, and a closed circle. -/
def lens : Diagram Bool :=
  Diagram.mk 5 [false, true] 1 [(End.tangle 0, [], End.leg 0 0),
    (End.leg 0 1, [Mark.over 0], End.leg 1 1), (End.leg 0 2, [], End.leg 1 2),
    (End.leg 1 0, [], End.tangle 1), (End.tangle 2, [Mark.under 0], End.tangle 3),
    (End.tangle 4, [Mark.wen], End.cap 0)] [[]] [false]

/-- The long trefoil and the foam with two vertices are valid diagrams, and related to
themselves. -/
theorem valid_examples : trefoil.Valid ∧ lens.Valid ∧
    lens.boundary = [false, true, false, true, false] ∧ ORel trefoil trefoil ∧ WRel lens lens := by
  decide

/-- Tuples that are not valid diagrams: two strands that stop at the same tangle end, a vertex
with a free leg, a chord with two tails and no head, and a mark of a chord that is not
there. -/
def invalid : List (Diagram Bool) :=
  [Diagram.mk 3 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 2)] [] [],
    Diagram.mk 2 [true] 0 [(End.tangle 0, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 1)] [] [],
    Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 0], End.tangle 1)] [] [true],
    Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.tangle 1)] [] []]

/-- These tuples are not valid diagrams, and the relations of foams do not relate them to
anything, not even to themselves. -/
theorem not_valid : ∀ d ∈ invalid, ¬ d.Valid ∧ ¬ ORel d d ∧ ¬ WRel d d := by
  decide

/-- In a valid diagram every tangle end, leg of a vertex and cap is an end of exactly one
strand: twice the number of strands is the number of tangle ends and caps plus three times the
number of vertices. -/
theorem Valid.two_mul_length_strands {σ : Type} {d : Diagram σ} (h : d.Valid) :
    2 * d.strands.length = d.ends + 3 * d.vertices.length + d.caps := by
  have h1 := h.1.length_eq
  have h2 : d.strandEnds.length = 2 * d.strands.length := by
    simp [strandEnds, List.length_flatMap, mul_comm]
  have h3 : d.skeletonEnds.length = d.ends + (d.vertices.length * 3 + d.caps) := by
    simp [skeletonEnds, List.length_flatMap]
  omega

/-- The disjoint union of a crossing and a vertex, and of two crossings: the ends, vertices and
chords of the second diagram are numbered after those of the first. -/
theorem juxt_values :
    juxt (crossingRep true).1 (genRep (drawn false)).1 =
    Diagram.mk 7 [false] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
      (End.tangle 1, [Mark.under 0], End.tangle 3), (End.tangle 4, [], End.leg 0 0),
      (End.leg 0 1, [], End.tangle 5), (End.leg 0 2, [], End.tangle 6)] [] [true] ∧
    juxt (crossing true) (crossing false) =
    Diagram.mk 8 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
      (End.tangle 1, [Mark.under 0], End.tangle 3), (End.tangle 4, [Mark.over 1], End.tangle 6),
      (End.tangle 5, [Mark.under 1], End.tangle 7)] [] [true, false] := by
  decide

/-- Likewise for the caps, in the disjoint union of two of them. -/
theorem juxt_cap : juxt (genRep (Sum.inl (Sum.inr (Sum.inr ())))).1 (cap : Diagram Bool) =
    Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 0), (End.tangle 1, [], End.cap 1)] [] [] := by
  decide

/-- The operations on valid diagrams: a valid diagram is kept and a tuple that is not a valid
diagram counts as the empty diagram, in a disjoint union and under an operation; on valid
diagrams they are the disjoint union and the operation themselves; and a map whose value on
a valid diagram is not a valid diagram leaves it unchanged. -/
theorem proper_values :
    trefoil.proper = trefoil ∧ (∀ d ∈ invalid, d.proper = empty) ∧
    (∀ d ∈ invalid, properJuxt d (crossing true) = crossing true ∧
      properOp (Diagram.switch not (End.tangle 0)) d = empty) ∧
    properJuxt (crossing true) (crossing false) = juxt (crossing true) (crossing false) ∧
    properOp (Diagram.switch not (End.tangle 0)) (crossing true) =
      Diagram.switch not (End.tangle 0) (crossing true) ∧
    ∀ d ∈ invalid, properOp (fun _ => d) (crossing true) = crossing true := by
  decide

/-! ### The action of wiring diagrams -/

/-- The identity wiring diagram on one strand. -/
def idStrand : WiringDiagram [[false, true]] [false, true] :=
  WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide)

/-- The identity wiring diagram on two strands. -/
def idTwo : WiringDiagram [[false, false, true, true]] [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 6, 7, 0, 1, 2, 3] 0 (by decide)

/-- The closure of a strand. -/
def closure : WiringDiagram [[false, true]] [] :=
  WiringDiagram.ofList [1, 0] 0 (by decide)

/-- A through strand and a closed circle, with no input. -/
def strandAndCircle : WiringDiagram [] [false, true] :=
  WiringDiagram.ofList [1, 0] 1 (by decide)

/-- Two tangles on two strands composed with a twist in between: the strands that leave the
first at its ends `2`, `3` enter the second at `1`, `0`, and those that leave the second at `2`,
`3` go to the ends `3`, `2` of the output. -/
def stack : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 9, 8, 7, 6, 2, 3] 0 (by decide)

/-- The wiring diagram that joins three crossings into the long trefoil: over the first, under
the second, over the third, under the first, over the second, under the third. -/
def trefoilWiring : WiringDiagram [[false, false, true, true], [false, false, true, true],
    [false, false, true, true]] [false, true] :=
  WiringDiagram.ofList [2, 13, 0, 12, 7, 6, 5, 4, 11, 10, 9, 8, 3, 1] 0 (by decide)

/-- The identity wiring diagrams act as the identity, and the closure of a strand does not
act on a crossing, which has four ends. -/
theorem rewire_id : ((genRep (Sum.inr ())).act₁ idStrand).1 = wen ∧
    ((crossingRep true).act₁ idTwo).1 = crossing true ∧
    ((crossingRep false).act₁ idTwo).1 = crossing false ∧
    ((crossingRep true).act₁ closure).1 = crossing true := by
  decide

/-- Two crossings composed with a twist: the strand that passes over the first crossing passes
under the second. -/
theorem act_stack : ((crossingRep true).act₂ stack (crossingRep false)).1 =
    Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 3),
      (End.tangle 1, [Mark.under 0, Mark.over 1], End.tangle 2)] [] [true, false] := by
  decide

/-- Three crossings wired into the long trefoil. -/
theorem act_trefoilWiring : act trefoilWiring
    [(crossingRep true).1, (crossingRep true).1, (crossingRep true).1] = trefoil := by
  decide

/-- The closure of a strand with a wen is a closed component with a wen and no tangle end; the
closure of the long trefoil is the trefoil knot; and a wiring diagram without inputs acts on the
empty diagram: its wire becomes a bare strand and its circle a bare closed component. -/
theorem rewire_closure :
    ((genRep (Sum.inr ())).act₁ closure).1 = Diagram.mk 0 [] 0 [] [[Mark.wen]] [] ∧
    rewire closure trefoil =
      Diagram.mk 0 [] 0 [] [[Mark.over 0, Mark.under 1, Mark.over 2, Mark.under 0, Mark.over 1,
        Mark.under 2]] [true, true, true] ∧
    rewire strandAndCircle (empty : Diagram Bool) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [] := by
  decide

/-- A diagram whose ends do not have the directions of the inputs is returned unchanged. -/
theorem rewire_of_boundary_ne {σ : Type} {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram σ) (h : d.boundary ≠ ins.flatten) :
    rewire D d = d := by
  simp [rewire, h]

/-- The results of the actions above are valid diagrams with the ends of the outputs. -/
theorem valid_act : ((crossingRep true).act₂ stack (crossingRep false)).1.Valid ∧
    ((crossingRep true).act₂ stack (crossingRep false)).1.boundary = [false, false, true, true] ∧
    (rewire closure trefoil).Valid ∧ (rewire closure trefoil).ends = 0 := by
  decide

/-! ### The relations -/

/-- A bare strand. -/
def strand : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []

/-- Two bare parallel strands. -/
def twoStrands : Diagram Bool :=
  Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] []

/-- A strand with a kink of sign `s`: the over passage comes first if `first` holds. -/
def kink (first s : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0
    [(End.tangle 0, if first then [Mark.over 0, Mark.under 0] else [Mark.under 0, Mark.over 0],
      End.tangle 1)] [] [s]

/-- The spun first Reidemeister move turns a kink over and keeps its sign; the kink cannot be
removed (the first Reidemeister move is not a relation), nor can its sign change. -/
theorem oRel_r1s : ORel (kink true true) (kink false true) ∧
    ¬ ORel (kink true true) (kink false false) ∧ ¬ ORel (kink true true) strand := by
  decide

/-- Two strands, the first passing twice over the second, with crossings of signs `s` and
`s'`. -/
def twice (s s' : Bool) : Diagram Bool :=
  Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 2),
    (End.tangle 1, [Mark.under 0, Mark.under 1], End.tangle 3)] [] [s, s']

/-- The second Reidemeister move removes two crossings of opposite signs, not two crossings of
the same sign, and it is stated in one direction; the upper strand may be a closed circle,
and a wen on it stays. -/
theorem oRel_r2 : ORel (twice true false) twoStrands ∧ ¬ ORel (twice true true) twoStrands ∧
    ¬ ORel twoStrands (twice true false) ∧
    ORel (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 0, Mark.under 1], End.tangle 1)]
        [[Mark.over 0, Mark.over 1, Mark.wen]] [true, false])
      (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[Mark.wen]] []) := by
  decide

/-- Three strands that cross pairwise, the first over the two others and the second over the
third, each meeting its two crossings in the order given by `first`; the signs are `s`. -/
def triple (first : Bool) (s : List Bool) : Diagram Bool :=
  Diagram.mk 6 [] 0
    (if first then [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 3),
      (End.tangle 1, [Mark.under 0, Mark.over 2], End.tangle 4),
      (End.tangle 2, [Mark.under 1, Mark.under 2], End.tangle 5)]
    else [(End.tangle 0, [Mark.over 1, Mark.over 0], End.tangle 3),
      (End.tangle 1, [Mark.over 2, Mark.under 0], End.tangle 4),
      (End.tangle 2, [Mark.under 2, Mark.under 1], End.tangle 5)]) [] s

/-- The third Reidemeister move for three strands that run in the same direction: the three
crossings have the same sign. With signs that three lines in the plane cannot have, the move
is not a relation. -/
theorem oRel_r3 : ORel (triple true [true, true, true]) (triple false [true, true, true]) ∧
    ORel (triple true [false, false, false]) (triple false [false, false, false]) ∧
    ¬ ORel (triple true [true, false, true]) (triple false [true, false, true]) ∧
    ¬ ORel (triple true [false, true, true]) (triple false [false, true, true]) := by
  decide

/-- The three strands of `triple` with the bottom strand reversed: it runs from the tangle
end `5` to the tangle end `2` and meets its two crossings in the other order. -/
def tripleRev (first : Bool) (s : List Bool) : Diagram Bool :=
  Diagram.mk 6 [] 0
    (if first then [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 3),
      (End.tangle 1, [Mark.under 0, Mark.over 2], End.tangle 4),
      (End.tangle 5, [Mark.under 2, Mark.under 1], End.tangle 2)]
    else [(End.tangle 0, [Mark.over 1, Mark.over 0], End.tangle 3),
      (End.tangle 1, [Mark.over 2, Mark.under 0], End.tangle 4),
      (End.tangle 5, [Mark.under 1, Mark.under 2], End.tangle 2)]) [] s

/-- The third Reidemeister move depends on the directions of the strands: with the bottom
strand reversed its two crossings change sign, so the signs `+, -, -` are those of three
lines in the plane and `+, +, +` are not; for three strands that run in the same direction
the signs `+, +, -` are not allowed. The second Reidemeister move also holds for two strands
that run in opposite directions. -/
theorem oRel_r3_reversed :
    ORel (tripleRev true [true, false, false]) (tripleRev false [true, false, false]) ∧
    ¬ ORel (tripleRev true [true, true, true]) (tripleRev false [true, true, true]) ∧
    ¬ ORel (triple true [true, true, false]) (triple false [true, true, false]) ∧
    ORel (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 2),
        (End.tangle 3, [Mark.under 1, Mark.under 0], End.tangle 1)] [] [true, false])
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 3, [], End.tangle 1)] [] []) := by
  decide

/-- The three strands of `triple` with the middle strand reversed: it runs from the tangle
end `4` to the tangle end `1` and meets its two crossings in the other order. -/
def tripleMid (first : Bool) (s : List Bool) : Diagram Bool :=
  Diagram.mk 6 [] 0
    (if first then [(End.tangle 0, [Mark.over 0, Mark.over 1], End.tangle 3),
      (End.tangle 4, [Mark.over 2, Mark.under 0], End.tangle 1),
      (End.tangle 2, [Mark.under 1, Mark.under 2], End.tangle 5)]
    else [(End.tangle 0, [Mark.over 1, Mark.over 0], End.tangle 3),
      (End.tangle 4, [Mark.under 0, Mark.over 2], End.tangle 1),
      (End.tangle 2, [Mark.under 2, Mark.under 1], End.tangle 5)]) [] s

/-- With the middle strand reversed, its crossings with the top and with the bottom strand
change sign: the third Reidemeister move holds for the signs `+, -, +`, and neither for
`+, +, +` nor for `+, +, -`. -/
theorem oRel_r3_middle :
    ORel (tripleMid true [true, false, true]) (tripleMid false [true, false, true]) ∧
    ¬ ORel (tripleMid true [true, true, true]) (tripleMid false [true, true, true]) ∧
    ¬ ORel (tripleMid true [true, true, false]) (tripleMid false [true, true, false]) := by
  decide

/-- A strand that meets two other strands, passing over both if `above` holds and under both
otherwise, in the order given by `first`. -/
def passTwo (above first : Bool) : Diagram Bool :=
  Diagram.mk 6 [] 0
    [(End.tangle 0,
      if above then (if first then [Mark.over 0, Mark.over 1] else [Mark.over 1, Mark.over 0])
      else (if first then [Mark.under 0, Mark.under 1] else [Mark.under 1, Mark.under 0]),
      End.tangle 3),
    (End.tangle 1, [if above then Mark.under 0 else Mark.over 0], End.tangle 4),
    (End.tangle 2, [if above then Mark.under 1 else Mark.over 1], End.tangle 5)] [] [true, false]

/-- Overcrossings commute, undercrossings do not. -/
theorem oRel_oc : ORel (passTwo true true) (passTwo true false) ∧
    ¬ ORel (passTwo false true) (passTwo false false) := by
  decide

/-- A capped strand and a second strand that passes over it next to the cap if `above` holds,
under it otherwise. -/
def capCrossing (above : Bool) : Diagram Bool :=
  Diagram.mk 3 [] 1 [(End.tangle 0, [if above then Mark.under 0 else Mark.over 0], End.cap 0),
    (End.tangle 1, [if above then Mark.over 0 else Mark.under 0], End.tangle 2)] [] [true]

/-- The capped strand and the second strand, without crossing. -/
def capStrand : Diagram Bool :=
  Diagram.mk 3 [] 1 [(End.tangle 0, [], End.cap 0), (End.tangle 1, [], End.tangle 2)] [] []

/-- A cap can be pulled out from under a strand, not from over a strand. -/
theorem oRel_cp : ORel (capCrossing true) capStrand ∧ ¬ ORel (capCrossing false) capStrand := by
  decide

/-- A vertex of type `t` with two incoming edges and a strand that crosses the stem next to
the vertex, under the stem if `below` holds and over it otherwise, in a crossing of sign
`s`. -/
def stemCrossing (t below s : Bool) : Diagram Bool :=
  Diagram.mk 5 [t] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [if below then Mark.over 0 else Mark.under 0], End.tangle 2),
    (End.tangle 3, [if below then Mark.under 0 else Mark.over 0], End.tangle 4)] [] [s]

/-- A vertex of type `t` with two incoming edges and a strand that crosses the inner and the
outer edge next to the vertex, under them if `below` holds, in crossings of signs `s`; it
meets the inner edge first if `innerFirst` holds. -/
def legCrossings (t below innerFirst : Bool) (s : List Bool) : Diagram Bool :=
  Diagram.mk 5 [t] 0
    [(End.tangle 0, [if below then Mark.over 1 else Mark.under 1], End.leg 0 2),
    (End.tangle 1, [if below then Mark.over 0 else Mark.under 0], End.leg 0 1),
    (End.leg 0 0, [], End.tangle 2),
    (End.tangle 3,
      if below then
        (if innerFirst then [Mark.under 0, Mark.under 1] else [Mark.under 1, Mark.under 0])
      else (if innerFirst then [Mark.over 0, Mark.over 1] else [Mark.over 1, Mark.over 0]),
      End.tangle 4)] [] s

/-- The fourth Reidemeister move: a strand under the stem of a vertex with two incoming edges
moves under these edges, in two crossings of the sign of the old one. At a vertex of type `true`
it meets the inner edge first when the crossing is positive, the outer edge first when it is
negative; at a vertex of type `false` it is the opposite. Likewise for a strand over the stem. -/
theorem oRel_r4 :
    ORel (stemCrossing true true true) (legCrossings true true true [true, true]) ∧
    ORel (stemCrossing true true false) (legCrossings true true false [false, false]) ∧
    ¬ ORel (stemCrossing true true true) (legCrossings true true false [true, true]) ∧
    ¬ ORel (stemCrossing true true true) (legCrossings true true true [true, false]) ∧
    ORel (stemCrossing true false true) (legCrossings true false true [true, true]) ∧
    ¬ ORel (stemCrossing true false true) (legCrossings true false true [false, true]) ∧
    ORel (stemCrossing false true true) (legCrossings false true false [true, true]) ∧
    ¬ ORel (stemCrossing false true true) (legCrossings false true true [true, true]) ∧
    ORel (stemCrossing false true false) (legCrossings false true true [false, false]) ∧
    ¬ ORel (stemCrossing false true false) (legCrossings false true false [false, false]) := by
  decide

/-- The diagram `d` with its strand number `k` reversed; the strand carries at most one
mark. -/
def flip (k : ℕ) (d : Diagram Bool) : Diagram Bool :=
  d.setStrands (d.strands.modify k fun s => (s.2.2, s.2.1, s.1))

/-- The fourth Reidemeister move at a vertex one of whose two other edges points away from it,
as the stem does: the crossing with this edge has the opposite sign, be it the outer edge
(strand `0` reversed) or the inner one (strand `1`). -/
theorem moveR4_mixed :
    moveR4 false 0 0 (flip 0 (stemCrossing true true true)) =
      flip 0 (legCrossings true true true [true, false]) ∧
    ORel (flip 0 (stemCrossing true true true))
      (flip 0 (legCrossings true true true [true, false])) ∧
    ¬ ORel (flip 0 (stemCrossing true true true))
      (flip 0 (legCrossings true true true [true, true])) ∧
    ORel (flip 1 (stemCrossing true true true))
      (flip 1 (legCrossings true true true [false, true])) ∧
    ¬ ORel (flip 1 (stemCrossing true true true))
      (flip 1 (legCrossings true true true [true, true])) := by
  decide

/-- The fourth Reidemeister move at a vertex with all three edges reversed: the crossings change
sign and the order in which the strand meets the two edges stays. Under a negative crossing with
the stem of the vertex of type `true` it meets the inner edge first, in two negative crossings,
and the outer edge first under a positive one; the order cannot be chosen otherwise. -/
theorem moveR4_reversed :
    ORel (flip 2 (flip 1 (flip 0 (stemCrossing true true false))))
      (flip 2 (flip 1 (flip 0 (legCrossings true true true [false, false])))) ∧
    ORel (flip 2 (flip 1 (flip 0 (stemCrossing true true true))))
      (flip 2 (flip 1 (flip 0 (legCrossings true true false [true, true])))) ∧
    ¬ ORel (flip 2 (flip 1 (flip 0 (stemCrossing true true false))))
      (flip 2 (flip 1 (flip 0 (legCrossings true true false [false, false])))) := by
  decide

/-- When only the stem is reversed the crossings with the two edges have the sign opposite to the
crossing with the stem. The order and the signs cannot be chosen otherwise. -/
theorem moveR4_stem_in :
    ORel (flip 2 (stemCrossing true true false))
      (flip 2 (legCrossings true true true [true, true])) ∧
    ¬ ORel (flip 2 (stemCrossing true true false))
      (flip 2 (legCrossings true true true [false, false])) ∧
    ¬ ORel (flip 2 (stemCrossing true true false))
      (flip 2 (legCrossings true true false [true, true])) := by
  decide

/-- Two strands with one crossing of sign `s` and a wen on the first strand, before the
crossing if `before` holds and after it otherwise; the first strand passes over if `above`
holds. -/
def wenCrossing (above before s : Bool) : Diagram Bool :=
  Diagram.mk 4 [] 0
    [(End.tangle 0,
      if before then [Mark.wen, if above then Mark.over 0 else Mark.under 0]
      else [if above then Mark.over 0 else Mark.under 0, Mark.wen], End.tangle 2),
    (End.tangle 1, [if above then Mark.under 0 else Mark.over 0], End.tangle 3)] [] [s]

/-- The flip relations: a wen moves past an under passage and nothing else changes; it moves
past an over passage and the sign of the crossing changes. -/
theorem wRel_fr : WRel (wenCrossing false true true) (wenCrossing false false true) ∧
    ¬ WRel (wenCrossing false true true) (wenCrossing false false false) ∧
    WRel (wenCrossing true true true) (wenCrossing true false false) ∧
    ¬ WRel (wenCrossing true true true) (wenCrossing true false true) := by
  decide

/-- A strand with `n` wens. -/
def wens (n : ℕ) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, List.replicate n Mark.wen, End.tangle 1)] [] []

/-- Two wens cancel; a single wen does not disappear, unless it is next to a cap. The wen
relations are not relations of orientable foams. -/
theorem wRel_w2_cw : WRel (wens 2) strand ∧ WRel (wens 3) (wens 1) ∧ ¬ WRel (wens 1) strand ∧
    WRel (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.wen], End.cap 0)] [] []) cap ∧
    ¬ ORel (wens 2) strand := by
  decide

/-- The vertex of type `t` with two incoming edges and one outgoing edge, with `a` wens on
the outer edge, `b` on the inner edge and `c` on the stem. -/
def wenVertex (t : Bool) (a b c : ℕ) : Diagram Bool :=
  Diagram.mk 3 [t] 0 [(End.tangle 0, List.replicate a Mark.wen, End.leg 0 2),
    (End.tangle 1, List.replicate b Mark.wen, End.leg 0 1),
    (End.leg 0 0, List.replicate c Mark.wen, End.tangle 2)] [] []

/-- The twisted vertex relation: three wens around a vertex are removed and the type of the
vertex changes; the type does not stay, and two wens do not suffice, whichever edge has
none. -/
theorem wRel_tv : WRel (wenVertex true 1 1 1) (wenVertex false 0 0 0) ∧
    ¬ WRel (wenVertex true 1 1 1) (wenVertex true 0 0 0) ∧
    ¬ WRel (wenVertex true 1 1 0) (wenVertex false 0 0 0) ∧
    ¬ WRel (wenVertex true 1 0 1) (wenVertex false 0 0 0) ∧
    ¬ WRel (wenVertex true 0 1 1) (wenVertex false 0 0 0) := by
  decide

/-- The vertex of type `t` whose stem comes from the tangle end, with `a` wens, and whose inner and
outer edges are the two ends of one edge, with `b` wens. -/
def lollipop (t : Bool) (a b : ℕ) : Diagram Bool :=
  Diagram.mk 1 [t] 0 [(End.tangle 0, List.replicate a Mark.wen, End.leg 0 0),
    (End.leg 0 1, List.replicate b Mark.wen, End.leg 0 2)] [] []

/-- At a vertex with an edge back to itself the twisted vertex relation takes two wens off that
edge, one at each end: a single wen does not count at both ends, and no sequence of relations and
operations removes it. -/
theorem wRel_tv_lollipop : WRel (lollipop true 1 2) (lollipop false 0 0) ∧
    ¬ Cong WRel foamAux (lollipop true 1 1) (lollipop false 0 0) :=
  ⟨by decide, fun h => absurd (Cong.edgeParities_perm h) (by decide)⟩

/-- With the wen relations the first Reidemeister move, the commutation of undercrossings,
pulling a cap out from over a strand and removing two crossings of equal signs are still no
relations, while every relation of orientable foams is one. -/
theorem not_wRel : ¬ WRel (kink true true) strand ∧
    ¬ WRel (passTwo false true) (passTwo false false) ∧ ¬ WRel (capCrossing false) capStrand ∧
    ¬ WRel (twice true true) twoStrands ∧ WRel (twice true false) twoStrands := by
  decide

/-- The diagram `d` with a wen put at the place `i` of its strand number `k`. -/
def wenIn (k i : ℕ) (d : Diagram Bool) : Diagram Bool :=
  d.setStrands (d.strands.modify k fun s => (s.1, s.2.1.insertIdx i Mark.wen, s.2.2))

/-- The moves are local: none of them reaches across a wen between two passages, between a passage
and a vertex, or between a passage and a cap, and without a wen next to it a crossing keeps its
sign. -/
theorem not_wRel_apart :
    ¬ WRel (wenIn 0 1 (kink true true)) (wenIn 0 1 (kink false true)) ∧
    ¬ WRel (wenIn 0 1 (twice true false)) (wenIn 0 0 twoStrands) ∧
    ¬ WRel (wenIn 1 1 (twice true false)) (wenIn 1 0 twoStrands) ∧
    (∀ k < 3, ∀ a b c, ¬ WRel (wenIn k 1 (triple true [a, b, c]))
      (wenIn k 1 (triple false [a, b, c]))) ∧
    ¬ WRel (wenIn 0 1 (passTwo true true)) (wenIn 0 1 (passTwo true false)) ∧
    ¬ WRel (wenIn 0 1 (capCrossing true)) (wenIn 0 0 capStrand) ∧
    ¬ WRel (wenIn 2 0 (stemCrossing true true true))
      (wenIn 2 0 (legCrossings true true true [true, true])) ∧
    ¬ WRel (crossing true) (crossing false) := by
  decide

/-- The closed components may be listed in another order. -/
theorem oRel_loops : ORel (Diagram.mk 0 [] 0 [] [[Mark.over 0], [Mark.under 0]] [true])
    (Diagram.mk 0 [] 0 [] [[Mark.under 0], [Mark.over 0]] [true]) := by
  decide

/-- The relations hold between valid diagrams only. -/
theorem WRel.valid {d d' : Diagram Bool} (h : WRel d d') : d.Valid ∧ d'.Valid := by
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> exact ⟨h1, h2⟩

/-- A valid diagram is related to itself, and the relations of orientable w-tangled foams
are relations of w-tangled foams. -/
theorem wRel_refl_of_oRel {d d' : Diagram Bool} :
    (d.Valid → ORel d d ∧ WRel d d) ∧ (ORel d d' → WRel d d') :=
  ⟨fun h => ⟨⟨h, h, Or.inl ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩⟩,
    Or.inl ⟨h, h, Or.inl ⟨rfl, rfl, rfl, rfl, List.Perm.refl _, List.Perm.refl _⟩⟩⟩, Or.inl⟩

/-- Diagrams that differ in the order in which their strands are listed are related, and the
crossings may be renumbered. -/
theorem oRel_same_renumber :
    ORel twoStrands (Diagram.mk 4 [] 0
      [(End.tangle 1, [], End.tangle 3), (End.tangle 0, [], End.tangle 2)] [] []) ∧
    ORel (twice true false)
      (Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 1, Mark.over 0], End.tangle 2),
        (End.tangle 1, [Mark.under 1, Mark.under 0], End.tangle 3)] [] [false, true]) := by
  decide

/-- The closed trefoil, as the word of its passages from some starting point. -/
def closedTrefoil (w : List Mark) : Diagram Bool :=
  Diagram.mk 0 [] 0 [] [w] [true, true, true]

/-- A closed component has no first passage: the closed trefoil read from its over passage `0` and
read from its under passage `2` are related.  A strand with two ends has one: the long trefoils with
these two words are not related. -/
theorem oRel_closedTrefoil :
    ORel (closedTrefoil [Mark.over 0, Mark.under 1, Mark.over 2, Mark.under 0, Mark.over 1,
        Mark.under 2])
      (closedTrefoil [Mark.under 2, Mark.over 0, Mark.under 1, Mark.over 2, Mark.under 0,
        Mark.over 1]) ∧
    ¬ ORel trefoil (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.under 2, Mark.over 0, Mark.under 1,
      Mark.over 2, Mark.under 0, Mark.over 1], End.tangle 1)] [] [true, true, true]) := by
  decide

/-- The relations count the wens on a strand modulo two: the strands with `m` and with `n`
wens are joined by a chain of relations of w-tangled foams and of forgettings of crossings,
each step taken in either direction, exactly when `m` and `n` have the same parity. In
particular no such chain removes the wen. Two wens cancel by W²; and every relation keeps the
parity of the number of wens on an edge between two tangle ends
(`WFoamB.edgeParities_perm_of_eqvGen`). This is a statement about chains of relations between
diagrams; for the congruence that they generate see `class_wens_iff`. -/
theorem eqvGen_wens_iff (m n : ℕ) :
    Relation.EqvGen (fun d d' : Diagram Bool => WRel d d' ∨ Forget d d') (wens m) (wens n) ↔
      m % 2 = n % 2 := by
  constructor
  · intro h
    have hk : ∀ k, (wens k).edgeParities =
        [(End.tangle 0, decide (k % 2 = 1), End.tangle 1)] := by
      intro k
      have hc : wenCount (List.replicate k Mark.wen) = k := List.count_replicate_self
      change [(End.tangle 0, edgeParity (End.twist []) (End.tangle 0)
        (wenCount (List.replicate k Mark.wen)) (End.tangle 1), End.tangle 1)] = _
      rw [hc]
      change [(End.tangle 0, (true && (decide (k % 2 = 1) != (false != false))),
        End.tangle 1)] = _
      simp
    have hp := edgeParities_perm_of_eqvGen h
    rw [hk, hk, List.perm_singleton] at hp
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true, decide_eq_decide] at hp
    omega
  · intro h
    have hv : ∀ k, (wens k).Valid := by
      intro k
      have hm : (wens k).marks.filter (fun x => x ≠ Mark.wen) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have hx' : x ∈ List.replicate k Mark.wen := by
          simpa [Diagram.marks, Diagram.words, wens] using hx
        simp [List.eq_of_mem_replicate hx']
      exact ⟨List.Perm.refl _, by rw [hm]; exact List.Perm.refl _⟩
    have step : ∀ k, Relation.EqvGen (fun d d' : Diagram Bool => WRel d d' ∨ Forget d d')
        (wens (k + 2)) (wens k) :=
      fun k => Relation.EqvGen.rel _ _ (Or.inl (Or.inr ⟨hv _, hv _, Or.inr (Or.inl rfl)⟩))
    have red : ∀ k, Relation.EqvGen (fun d d' : Diagram Bool => WRel d d' ∨ Forget d d')
        (wens k) (wens (k % 2)) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases Nat.lt_or_ge k 2 with hk | hk
        · rw [Nat.mod_eq_of_lt hk]
          exact Relation.EqvGen.refl _
        · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
          rw [Nat.add_mod_right]
          exact Relation.EqvGen.trans _ _ _ (step j) (ih j (by omega))
    have hn := red n
    rw [← h] at hn
    exact Relation.EqvGen.trans _ _ _ (red m) (Relation.EqvGen.symm _ _ hn)

/-- The point of the skeleton at which an end of an edge lies: the three legs of a vertex lie
at one point, named by the stem; a tangle end or a cap is a point by itself. -/
def point : End → End
  | End.leg v _ => End.leg v 0
  | ε => ε

/-- The list `l` of edges of the diagram `d`, each with the direction in which it is run
through (`true` for the direction of the edge), is a path in the skeleton of `d` from the
point `a` to the point `b`: each edge starts at the point where the previous one stops. -/
def IsPath (d : Diagram Bool) : End → List (Strand × Bool) → End → Prop
  | a, [], b => a = b
  | a, (s, fwd) :: l, b => s ∈ d.strands ∧ a = point (if fwd then s.1 else s.2.2) ∧
      IsPath d (point (if fwd then s.2.2 else s.1)) l b

/-- The number of wens along a path. -/
def pathWens (l : List (Strand × Bool)) : ℕ :=
  (l.map fun x => wenCount x.1.2.1).sum

/-- Lemma 4.19 of the source: a valid diagram with an even number of wens along every path
between two tangle ends, along every closed path of its skeleton and on every closed component
is joined to a diagram without wens by a chain of relations of w-tangled foams, each of them
one of the wen relations FR, W², CW and TV, taken in either direction. A path may run through
an edge more than once. -/
theorem wens_cancel {d : Diagram Bool} (hd : d.Valid)
    (hpath : ∀ i j l, IsPath d (End.tangle i) l (End.tangle j) → pathWens l % 2 = 0)
    (hcycle : ∀ a l, IsPath d a l a → pathWens l % 2 = 0)
    (hloop : ∀ w ∈ d.loops, wenCount w % 2 = 0) :
    ∃ d', Mark.wen ∉ d'.marks ∧ Relation.EqvGen
      (fun a b => WRel a b ∧ (MoveFR a b ∨ MoveW2 a b ∨ MoveCW a b ∨ MoveTV a b)) d d' := by
  have hpoint : ∀ ε : End, point ε = ε.root := fun ε => by
    induction ε using End.cases' with
    | tangle i => rfl
    | leg v l => rfl
    | cap k => rfl
  have bridge : ∀ {a b : End} {q : Bool}, d.Walk a b q →
      ∃ l, IsPath d a l b ∧ q = decide (pathWens l % 2 = 1) := by
    intro a b q h
    induction h with
    | nil a => exact ⟨[], rfl, rfl⟩
    | @fwd s hs c q _ ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      refine ⟨(s, true) :: l, ⟨hs, (hpoint _).symm, by rw [hpoint]; exact hl⟩, ?_⟩
      have : pathWens ((s, true) :: l) = wenCount s.2.1 + pathWens l := by simp [pathWens]
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one (wenCount s.2.1) with h0 | h0 <;>
        rcases Nat.mod_two_eq_zero_or_one (pathWens l) with h1 | h1 <;>
        simp [h0, h1, Nat.add_mod]
    | @bwd s hs c q _ ih =>
      obtain ⟨l, hl, rfl⟩ := ih
      refine ⟨(s, false) :: l, ⟨hs, (hpoint _).symm, by rw [hpoint]; exact hl⟩, ?_⟩
      have : pathWens ((s, false) :: l) = wenCount s.2.1 + pathWens l := by simp [pathWens]
      rw [this]
      rcases Nat.mod_two_eq_zero_or_one (wenCount s.2.1) with h0 | h0 <;>
        rcases Nat.mod_two_eq_zero_or_one (pathWens l) with h1 | h1 <;>
        simp [h0, h1, Nat.add_mod]
  obtain ⟨d', hr, hm⟩ := Diagram.exists_wenFree_of_walks hd
    (fun i j q h => by
      obtain ⟨l, hl, rfl⟩ := bridge h
      simp [hpath i j l hl])
    (fun a q h => by
      obtain ⟨l, hl, rfl⟩ := bridge h
      simp [hcycle a l hl])
    hloop
  exact ⟨d', hm, Relation.EqvGen.mono (fun a b h => ⟨h.wRel, h.2.2⟩) _ _ hr⟩

/-! ### The unzip -/

/-- A foam with a merging vertex of type `t` and a splitting vertex of type `t'`: the outer and
inner edges come from the tangle ends `0` and `1`, the stem between the vertices carries the
word `w`, the inner and outer edges leave to the ends `2` and `3`, and a further strand from `4`
to `5` carries the word `w'`. -/
def stemFoam (t t' : Bool) (w w' : List Mark) (s : List Bool) : Diagram Bool :=
  Diagram.mk 6 [t, t'] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, w, End.leg 1 0), (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3),
    (End.tangle 4, w', End.tangle 5)] [] s

/-- The result of unzipping the stem: the outer edges are joined into a strand from the
tangle end `0` to the tangle end `3` with the word `wo`, the inner edges into a strand from
`1` to `2` with the word `wi`. -/
def unzipped (wo wi w' : List Mark) (s : List Bool) : Diagram Bool :=
  Diagram.mk 6 [] 0 [(End.tangle 0, wo, End.tangle 3), (End.tangle 1, wi, End.tangle 2),
    (End.tangle 4, w', End.tangle 5)] [] s

/-- Unzipping a bare stem between a merging vertex and a splitting vertex of the other type
gives two parallel strands; the edge may be named by either of its two ends. -/
theorem unzip_bare : unzip (End.leg 0 0) (stemFoam true false [] [] []) = unzipped [] [] [] [] ∧
    unzip (End.leg 1 0) (stemFoam true false [] [] []) = unzipped [] [] [] [] := by
  decide

/-- A strand that passes over the stem passes over both copies, in two crossings of the sign of
the old one: over the outer copy first when the crossing is positive, over the inner copy first
when it is negative. The order is the opposite when the vertices have the other types. -/
theorem unzip_under_strand :
    unzip (End.leg 0 0) (stemFoam true false [Mark.under 0] [Mark.over 0] [true]) =
      unzipped [Mark.under 1] [Mark.under 0] [Mark.over 1, Mark.over 0] [true, true] ∧
    unzip (End.leg 0 0) (stemFoam true false [Mark.under 0] [Mark.over 0] [false]) =
      unzipped [Mark.under 1] [Mark.under 0] [Mark.over 0, Mark.over 1] [false, false] ∧
    unzip (End.leg 0 0) (stemFoam false true [Mark.under 0] [Mark.over 0] [true]) =
      unzipped [Mark.under 1] [Mark.under 0] [Mark.over 0, Mark.over 1] [true, true] := by
  decide

/-- The order is also the opposite when a wen stands on the stem before the crossing, not after
it. -/
theorem unzip_under_strand_wen :
    unzip (End.leg 0 0) (stemFoam true true [Mark.wen, Mark.under 0] [Mark.over 0] [true]) =
      unzipped [Mark.wen, Mark.under 1] [Mark.wen, Mark.under 0] [Mark.over 0, Mark.over 1]
        [true, true] ∧
    unzip (End.leg 0 0) (stemFoam true true [Mark.under 0, Mark.wen] [Mark.over 0] [true]) =
      unzipped [Mark.under 1, Mark.wen] [Mark.under 0, Mark.wen] [Mark.over 1, Mark.over 0]
        [true, true] := by
  decide

/-- A strand that passes under the stem passes under both copies: under the inner copy first
when the crossing is positive, under the outer copy first when it is negative; and the other way
round when the vertices have the types `false` and `true`, where the two copies lie the other
way round. -/
theorem unzip_over_strand :
    unzip (End.leg 0 0) (stemFoam true false [Mark.over 0] [Mark.under 0] [true]) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 0, Mark.under 1] [true, true] ∧
    unzip (End.leg 0 0) (stemFoam true false [Mark.over 0] [Mark.under 0] [false]) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [false, false] ∧
    unzip (End.leg 0 0) (stemFoam false true [Mark.over 0] [Mark.under 0] [true]) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [true, true] ∧
    unzip (End.leg 0 0) (stemFoam false true [Mark.over 0] [Mark.under 0] [false]) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 0, Mark.under 1] [false, false] := by
  decide

/-- The order in which `unzip` lists the two over passages of a strand that passes over the
doubled edge is a matter of choice: the foam with the other order is the same foam by one
instance of the relation OC. The order of the two under passages is not: the foam in which a
strand passes under the two copies in the other order is not obtained from the unzip by an
instance of a relation of orientable w-tangled foams or of a wen relation (UC does not hold). -/
theorem unzip_order :
    ORel (unzip (End.leg 0 0) (stemFoam true false [Mark.under 0] [Mark.over 0] [true]))
      (unzipped [Mark.under 1] [Mark.under 0] [Mark.over 0, Mark.over 1] [true, true]) ∧
    ¬ ORel (unzip (End.leg 0 0) (stemFoam true false [Mark.over 0] [Mark.under 0] [true]))
      (unzipped [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [true, true]) ∧
    ¬ WRel (unzip (End.leg 0 0) (stemFoam true false [Mark.over 0] [Mark.under 0] [true]))
      (unzipped [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [true, true]) := by
  decide

/-- The foam `stemFoam` with vertices of types `t` and `!t` in which the further strand passes
under the two edges that come in at the first vertex, in crossings of sign `s`, under the inner
edge first if `innerFirst` holds. -/
def legFoam (t s innerFirst : Bool) : Diagram Bool :=
  Diagram.mk 6 [t, !t] 0 [(End.tangle 0, [Mark.over 1], End.leg 0 2),
    (End.tangle 1, [Mark.over 0], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
    (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3),
    (End.tangle 4, if innerFirst then [Mark.under 0, Mark.under 1]
      else [Mark.under 1, Mark.under 0], End.tangle 5)] [] [s, s]

/-- A strand under the stem next to the first vertex may be moved across this vertex, under the
two incoming edges, for both types of the vertices and both signs of the crossing. -/
theorem oRel_legFoam :
    ORel (stemFoam true false [Mark.over 0] [Mark.under 0] [true]) (legFoam true true true) ∧
    ORel (stemFoam true false [Mark.over 0] [Mark.under 0] [false]) (legFoam true false false) ∧
    ORel (stemFoam false true [Mark.over 0] [Mark.under 0] [true]) (legFoam false true false) ∧
    ORel (stemFoam false true [Mark.over 0] [Mark.under 0] [false])
      (legFoam false false true) := by
  decide

/-- The unzip agrees with the fourth Reidemeister move: after the moves of `oRel_legFoam` it gives
the same diagrams as before them, which are those of `unzip_over_strand`. -/
theorem unzip_r4 :
    unzip (End.leg 0 0) (legFoam true true true) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 0, Mark.under 1] [true, true] ∧
    unzip (End.leg 0 0) (legFoam true false false) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [false, false] ∧
    unzip (End.leg 0 0) (legFoam false true false) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [true, true] ∧
    unzip (End.leg 0 0) (legFoam false false true) =
      unzipped [Mark.over 1] [Mark.over 0] [Mark.under 0, Mark.under 1] [false, false] := by
  decide

/-- Two parallel strands, each with a wen and an over passage, the wen after the passage if
`a`, respectively `b`, holds, over a third strand that passes under the outer one first. -/
def wenUnzipped (a b : Bool) (s : List Bool) : Diagram Bool :=
  unzipped (if a then [Mark.over 1, Mark.wen] else [Mark.wen, Mark.over 1])
    (if b then [Mark.over 0, Mark.wen] else [Mark.wen, Mark.over 0])
    [Mark.under 1, Mark.under 0] s

/-- An edge with a wen is unzipped directly, and this agrees with moving the wen off first: the
stem has a wen and then passes over a strand in a positive crossing, and moving the wen past the
crossing makes it negative. The unzips of the two foams differ by moving the two wens past the
two crossings. -/
theorem unzip_wen_crossing :
    WRel (stemFoam true true [Mark.wen, Mark.over 0] [Mark.under 0] [true])
      (stemFoam true true [Mark.over 0, Mark.wen] [Mark.under 0] [false]) ∧
    unzip (End.leg 0 0) (stemFoam true true [Mark.wen, Mark.over 0] [Mark.under 0] [true]) =
      wenUnzipped false false [true, true] ∧
    unzip (End.leg 0 0) (stemFoam true true [Mark.over 0, Mark.wen] [Mark.under 0] [false]) =
      wenUnzipped true true [false, false] ∧
    WRel (wenUnzipped false false [true, true]) (wenUnzipped true false [true, false]) ∧
    WRel (wenUnzipped true false [true, false]) (wenUnzipped true true [false, false]) := by
  decide

/-- A crossing of the stem with itself becomes four crossings: each copy passes over the outer
and then the inner copy, and later under the inner and then the outer copy, as two parallel
strands with a positive kink do. -/
theorem unzip_kink :
    unzip (End.leg 0 0) (stemFoam true false [Mark.over 0, Mark.under 0] [] [true]) =
      unzipped [Mark.over 3, Mark.over 1, Mark.under 2, Mark.under 3]
        [Mark.over 2, Mark.over 0, Mark.under 0, Mark.under 1] [] [true, true, true, true] := by
  decide

/-- A stem with one wen between two vertices of the same type is unzipped, and each copy
carries a wen. -/
theorem unzip_wen : unzip (End.leg 0 0) (stemFoam true true [Mark.wen] [] []) =
    unzipped [Mark.wen] [Mark.wen] [] [] := by
  decide

/-- A merging vertex and a second vertex of type `t'` joined by their stems, with the word `w`
on the stem and the words `a` and `b` on the inner and the outer edge that leave the second
vertex. -/
def wenStemFoam (t' : Bool) (w a b : List Mark) : Diagram Bool :=
  Diagram.mk 6 [true, t'] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, w, End.leg 1 0), (End.leg 1 1, a, End.tangle 2), (End.leg 1 2, b, End.tangle 3),
    (End.tangle 4, [], End.tangle 5)] [] []

/-- The direct unzip of an edge with a wen is also what moving the wen off the edge through a
vertex gives: the foam with a wen on the stem is related, by adding two wens on each edge
that leaves the second vertex and then removing the three wens next to this vertex, to a foam
with a bare stem, the second vertex of the other type and a wen on each of these edges; the
unzip of its bare stem is the direct unzip of the stem with the wen. -/
theorem unzip_wen_tv :
    WRel (wenStemFoam true [Mark.wen] [Mark.wen, Mark.wen] [Mark.wen, Mark.wen])
      (stemFoam true true [Mark.wen] [] []) ∧
    WRel (wenStemFoam true [Mark.wen] [Mark.wen, Mark.wen] [Mark.wen, Mark.wen])
      (wenStemFoam false [] [Mark.wen] [Mark.wen]) ∧
    unzip (End.leg 0 0) (wenStemFoam false [] [Mark.wen] [Mark.wen]) =
      unzip (End.leg 0 0) (stemFoam true true [Mark.wen] [] []) := by
  decide

/-- A merging vertex whose stem ends in a cap and passes over a strand in a negative
crossing. -/
def discFoam : Diagram Bool :=
  Diagram.mk 4 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [Mark.over 0], End.cap 0), (End.tangle 2, [Mark.under 0], End.tangle 3)] []
    [false]

/-- The unzip returns the diagram unchanged for a bare stem between vertices of the same type,
for a stem with one wen between vertices of different types, at an end that is not the stem of a
vertex, for a capped edge, when one of the four other edges points the wrong way, and at every
tangle end and cap. -/
theorem unzip_unchanged :
    unzip (End.leg 0 0) (stemFoam true true [] [] []) = stemFoam true true [] [] [] ∧
    unzip (End.leg 0 0) (stemFoam true false [Mark.wen] [] []) =
      stemFoam true false [Mark.wen] [] [] ∧
    unzip (End.leg 0 1) (stemFoam true false [] [] []) = stemFoam true false [] [] [] ∧
    unzip (End.tangle 0) (stemFoam true false [] [] []) = stemFoam true false [] [] [] ∧
    unzip (End.leg 0 0) discFoam = discFoam ∧
    (∀ k ∈ [0, 1, 3, 4], unzip (End.leg 0 0) (flip k (stemFoam true false [] [] [])) =
      flip k (stemFoam true false [] [] [])) ∧
    ∀ (d : Diagram Bool) (i : ℕ), unzip (End.tangle i) d = d ∧ unzip (End.cap i) d = d :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The disc unzip: the capped stem becomes two capped edges, which pass over the strand in
two negative crossings, and the vertex disappears. -/
theorem discUnzip_discFoam : discUnzip (End.leg 0 0) discFoam =
    Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 1], End.cap 1),
      (End.tangle 1, [Mark.over 0], End.cap 0),
      (End.tangle 2, [Mark.under 1, Mark.under 0], End.tangle 3)] [] [false, false] := by
  decide

/-- The disc unzip when the three edges at the vertex point the other way: the result is the
disc unzip above with these edges reversed. -/
theorem discUnzip_reversed : discUnzip (End.leg 0 0)
    (Diagram.mk 4 [true] 1 [(End.leg 0 2, [], End.tangle 0), (End.leg 0 1, [], End.tangle 1),
      (End.cap 0, [Mark.over 0], End.leg 0 0), (End.tangle 2, [Mark.under 0], End.tangle 3)] []
      [true]) =
    Diagram.mk 4 [] 2 [(End.cap 1, [Mark.over 1], End.tangle 0),
      (End.cap 0, [Mark.over 0], End.tangle 1),
      (End.tangle 2, [Mark.under 1, Mark.under 0], End.tangle 3)] [] [true, true] := by
  decide

/-- The disc unzip does nothing to an edge between two vertices, at an end that is not the
stem of a vertex, or when one of the two other edges points away from the vertex. -/
theorem discUnzip_unchanged :
    discUnzip (End.leg 0 0) (stemFoam true false [] [] []) = stemFoam true false [] [] [] ∧
    discUnzip (End.leg 0 1) discFoam = discFoam ∧
    discUnzip (End.cap 0) discFoam = discFoam ∧
    ∀ k ∈ [0, 1], discUnzip (End.leg 0 0) (flip k discFoam) = flip k discFoam := by
  decide

/-- A merging vertex whose stem carries a wen and ends in a cap. -/
def wenDiscFoam : Diagram Bool :=
  Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [Mark.wen], End.cap 0)] [] []

/-- The disc unzip of a capped stem with a wen: each of the two capped edges carries a wen. -/
theorem discUnzip_wen : discUnzip (End.leg 0 0) wenDiscFoam =
    Diagram.mk 2 [] 2 [(End.tangle 0, [Mark.wen], End.cap 1),
      (End.tangle 1, [Mark.wen], End.cap 0)] [] [] := by
  decide

/-- The disc unzip of a capped stem that passes under a strand in a positive crossing: the
strand passes over the two capped edges, first over the one that continues the outer edge,
in two positive crossings. -/
theorem discUnzip_under_strand : discUnzip (End.leg 0 0)
    (Diagram.mk 4 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
      (End.leg 0 0, [Mark.under 0], End.cap 0), (End.tangle 2, [Mark.over 0], End.tangle 3)] []
      [true]) =
    Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.under 1], End.cap 1),
      (End.tangle 1, [Mark.under 0], End.cap 0),
      (End.tangle 2, [Mark.over 1, Mark.over 0], End.tangle 3)] [] [true, true] := by
  decide

/-- After the disc unzip the vertex is gone: a second disc unzip at the same stem changes
nothing. At a tangle end and at a cap the disc unzip changes no diagram. -/
theorem discUnzip_discUnzip :
    discUnzip (End.leg 0 0) (discUnzip (End.leg 0 0) discFoam) =
      discUnzip (End.leg 0 0) discFoam ∧
    ∀ (d : Diagram Bool) (i : ℕ), discUnzip (End.tangle i) d = d ∧ discUnzip (End.cap i) d = d :=
  ⟨by decide, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The unzip at an end is the unzip of an edge between two vertices and the disc unzip of a
capped edge. -/
theorem unzipAt_values :
    unzipAt (End.leg 0 0) (stemFoam true false [] [] []) = unzipped [] [] [] [] ∧
    unzipAt (End.leg 0 0) discFoam = discUnzip (End.leg 0 0) discFoam ∧
    unzipAt (End.leg 0 0) discFoam ≠ discFoam := by
  decide

/-- The unzipped diagrams are valid. -/
theorem valid_unzip :
    (unzip (End.leg 0 0) (stemFoam true false [Mark.over 0, Mark.under 0] [] [true])).Valid ∧
    (discUnzip (End.leg 0 0) discFoam).Valid := by
  decide

/-! ### The circuit algebras `wTF` and `wTFo` -/

/-- The object of `wTF` given by a generator is the class of its diagram, and its kind the class
of this diagram among the skeleta; the generating vertex named `true` has two incoming ends and
one outgoing end, the one named `false` one incoming and two outgoing ends. -/
theorem foamGen_values :
    (∀ g, (wTF.gen g).2.1 = Quot.mk _ (foamGen g) ∧ (wTF.gen g).1.1 = Quot.mk _ (foamGen g)) ∧
    (foamGen (drawn true)).boundary = [false, false, true] ∧
    (foamGen (drawn false)).boundary = [false, true, true] :=
  ⟨fun _ => ⟨rfl, rfl⟩, by decide⟩

/-- The vertices among the generators come in all combinations of the directions of their
edges: an end of the vertex of type `t` with the flags `a`, `b`, `c` is outgoing exactly when
its edge points away from the vertex, the stem being at the last end for `t = true` and at
the first for `t = false`, and the vertex keeps its type. With the directions in which the
two vertices are drawn these are the diagrams `vertex t`: two edges that merge into the stem,
and a stem that splits into two edges. -/
theorem vertexGen_values (t a b c : Bool) :
    (foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).boundary =
      (if t then [c, b, a] else [a, b, c]) ∧
    (foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).vertices = [t] ∧
    (wTF.gen (drawn t)).2.1 = Quot.mk _ (vertex t) ∧
    (vertex true : Diagram Bool) = Diagram.mk 3 [true] 0 [(End.tangle 0, [], End.leg 0 2),
      (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [] ∧
    (vertex false : Diagram Bool) = Diagram.mk 3 [false] 0 [(End.tangle 0, [], End.leg 0 0),
      (End.leg 0 1, [], End.tangle 1), (End.leg 0 2, [], End.tangle 2)] [] [] := by
  refine ⟨?_, rfl, rfl, by decide, by decide⟩
  cases t <;> cases a <;> cases b <;> cases c <;> decide

/-- The vertices among the generators are related by the orientation switches: the switch of
the stem, of the inner edge or of the outer edge of the vertex with the flags `a`, `b`, `c`
is the vertex of the same type with this edge reversed. -/
theorem switch_vertexGen (t a b c : Bool) :
    ((genRep (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).aux (Sum.inl (End.leg 0 0))).1 =
      foamGen (Sum.inl (Sum.inr (Sum.inl (t, !a, b, c)))) ∧
    ((genRep (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).aux (Sum.inl (End.leg 0 1))).1 =
      foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, !b, c)))) ∧
    ((genRep (Sum.inl (Sum.inr (Sum.inl (t, a, b, c))))).aux (Sum.inl (End.leg 0 2))).1 =
      foamGen (Sum.inl (Sum.inr (Sum.inl (t, a, b, !c)))) := by
  cases t <;> cases a <;> cases b <;> cases c <;> decide

/-- The orientation switch of the over strand of the positive crossing reverses this strand and
makes the crossing negative; that of a strand with a kink keeps the sign of the kink; and
switching twice gives the diagram back. -/
theorem switchEdge_values :
    ((crossingRep true).aux (Sum.inl (End.tangle 0))).1 =
    Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
      (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [false] ∧
    switchEdge (End.tangle 0) (kink true true) =
    Diagram.mk 2 [] 0 [(End.tangle 1, [Mark.under 0, Mark.over 0], End.tangle 0)] [] [true] ∧
    (((crossingRep true).aux (Sum.inl (End.tangle 0))).aux
      (Sum.inl (End.tangle 0))).1 = crossing true := by
  decide

/-- The three auxiliary operations of `wTF` on diagrams: the switch, the unzip, and the
deletion of a long strand, which removes the strand with the crossings on it and does nothing
to an edge that ends at a vertex. -/
theorem foamAux_values :
    ((crossingRep true).aux (Sum.inl (End.tangle 1))).1 =
      Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 2),
        (End.tangle 3, [Mark.under 0], End.tangle 1)] [] [false] ∧
    foamAux (Sum.inr (Sum.inl (End.leg 0 0))) (stemFoam true false [] [] []) =
      unzipped [] [] [] [] ∧
    ((crossingRep true).aux (Sum.inr (Sum.inr (End.tangle 0)))).1 = strand ∧
    foamAux (Sum.inr (Sum.inr (End.tangle 4))) (stemFoam true false [] [] []) =
      Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
        (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] [] ∧
    ((genRep (drawn true)).aux (Sum.inr (Sum.inr (End.tangle 0)))).1 =
      vertex true := by
  decide

/-- A long strand is deleted whichever way it runs; two ends at which strands start are not
glued. -/
theorem delete_reversed : Diagram.delete (End.tangle 1)
      (switchEdge (End.tangle 1) (crossing true)) = strand ∧
    contract 0 1 twoStrands = twoStrands := by
  decide

/-- An edge from the stem of a vertex to the inner leg of another vertex. -/
def stemToInner : Diagram Bool :=
  Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 2),
    (End.leg 1 2, [], End.tangle 3)] [] []

/-- The restrictions on the operations: an edge that is the stem of only one of its two vertices
is not unzipped, named at either end, and a capped edge, which is no long strand, is not
deleted. -/
theorem aux_restricted : stemToInner.Valid ∧
    unzipAt (End.leg 0 0) stemToInner = stemToInner ∧
    unzipAt (End.leg 1 1) stemToInner = stemToInner ∧
    Diagram.delete (End.tangle 0) (cap : Diagram Bool) = cap ∧
    Diagram.delete (End.cap 0) (cap : Diagram Bool) = cap := by
  decide

/-- Of three strands that cross, the first is deleted with its crossing; the two crossings of the
others keep their order and their signs. -/
theorem delete_keeps_signs : Diagram.delete (End.tangle 0)
      (Diagram.mk 6 [] 0 [(End.tangle 0, [Mark.over 0], End.tangle 3),
        (End.tangle 1, [Mark.under 0, Mark.over 1, Mark.over 2], End.tangle 4),
        (End.tangle 2, [Mark.under 1, Mark.under 2], End.tangle 5)] [] [true, true, false]) =
    twice true false := by
  decide

/-- The unzips and the deletions of long strands, which return their argument where they are
not defined, are defined at the same ends on congruent diagrams, so the default identifies no
two foams; they are defined somewhere: the disc unzip on the capped stem and the deletion of a
strand change the diagram, and the deletion at a cap does not. -/
theorem partial_operations :
    (∀ (a b : Diagram Bool), a.Valid → b.Valid →
      (Cong WRel foamAux a b ∨ Cong ORel ofoamAux a b) → ∀ ε,
        (unzipAt ε a = a ↔ unzipAt ε b = b) ∧
          (Diagram.delete ε a = a ↔ Diagram.delete ε b = b)) ∧
    unzipAt (End.leg 0 0) discFoam ≠ discFoam ∧
    Diagram.delete (End.tangle 0) strand ≠ strand ∧
    Diagram.delete (End.cap 0) (cap : Diagram Bool) = cap :=
  ⟨fun _ _ ha hb h ε => ⟨Cong.unzipAt_eq_self_iff ha hb h ε, Cong.delete_eq_self_iff ha hb h ε⟩,
    by decide, by decide, by decide⟩

/-- Wenjugation, the further auxiliary operation of `wTFo`, exchanges the two crossings and
changes the types of the vertices; by the twisted vertex relation, the wenjugate of a vertex
is what a wen on each of its three edges gives in `wTF`. -/
theorem ofoamAux_values :
    ofoamAux (Sum.inr ()) (crossingRep true).1 = crossing false ∧
    ofoamAux (Sum.inr ()) (wenVertex true 0 0 0) = wenVertex false 0 0 0 ∧
    WRel (wenVertex true 1 1 1) (wenjugate (wenVertex true 0 0 0)) ∧
    ofoamAux (Sum.inl (Sum.inl (End.tangle 0))) (crossing true) =
      switchEdge (End.tangle 0) (crossing true) := by
  decide

/-- Wenjugation is an involution. -/
theorem wenjugate_wenjugate (d : Diagram Bool) : wenjugate (wenjugate d) = d :=
  WFoamB.wenjugate_wenjugate d

/-- Wenjugation keeps diagrams valid. -/
theorem valid_wenjugate {d : Diagram Bool} (h : d.Valid) : (wenjugate d).Valid :=
  (WFoamB.valid_wenjugate d).2 h

/-- The operations take valid diagrams to valid diagrams, so that on foams they never meet a
tuple that is not a diagram: the disjoint union of two valid diagrams, the action of a wiring
diagram on a valid diagram and the auxiliary operations of `wTF` and of `wTF^o` on a valid
diagram are the operations on diagrams themselves. -/
theorem operations_of_valid {d e : Diagram Bool} (hd : d.Valid) (he : e.Valid) :
    properJuxt d e = juxt d e ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      (rewire D d).Valid ∧ properOp (rewire D) d = rewire D d) ∧
    (∀ i, (foamAux i d).Valid ∧ properOp (foamAux i) d = foamAux i d) ∧
    ∀ i, (ofoamAux i d).Valid ∧ properOp (ofoamAux i) d = ofoamAux i d :=
  ⟨properJuxt_of_valid hd he,
    fun _ _ D => ⟨hd.rewire D, properOp_of_valid hd (hd.rewire D)⟩,
    fun i => ⟨valid_foamAux hd i, properOp_of_valid hd (valid_foamAux hd i)⟩,
    fun i => ⟨valid_ofoamAux hd i, properOp_of_valid hd (valid_ofoamAux hd i)⟩⟩

/-- Wenjugation carries the relations of orientable w-tangled foams, and those of w-tangled
foams, to relations: diagrams related by a move have wenjugates related by the same move. -/
theorem rel_wenjugate {d d' : Diagram Bool} :
    (ORel d d' → ORel (wenjugate d) (wenjugate d')) ∧
    (WRel d d' → WRel (wenjugate d) (wenjugate d')) :=
  ⟨ORel.wenjugate, WRel.wenjugate⟩

/-- Related diagrams give the same class. -/
theorem class_eq_of_wRel {d d' : Diagram Bool} (h : WRel d d') :
    (Quot.mk _ d : FoamClass WRel foamAux) = Quot.mk _ d' :=
  Quot.sound (Cong.of _ _ h)

/-- Every kind of `wTF` is the skeleton of a diagram generated by the crossings, the vertices,
the cap and the wen. -/
theorem kind_generated (β : skeletonSig.Kind) :
    ∃ d, Generated foamGen foamAux d ∧ β.1 = Quot.mk _ d := by
  obtain ⟨x, ⟨d, hd, rfl⟩, hx⟩ := β.2
  exact ⟨d, hd, hx.symm⟩

/-- Every object of `wTF` is the class of a generated diagram, which is valid and whose
skeleton is the kind of the object. -/
theorem obj_generated {β : skeletonSig.Kind} (x : wTF.Obj β) :
    ∃ d, d.Valid ∧ Generated foamGen foamAux d ∧ x.1 = Quot.mk _ d ∧ β.1 = Quot.mk _ d := by
  obtain ⟨d, hd, h⟩ := x.2.1
  exact ⟨d, hd.valid (by decide), hd, h.symm, by rw [← x.2.2, ← h]; rfl⟩

/-- A tuple that is not a valid diagram is congruent to itself only, and in a disjoint union of
classes it counts as the empty diagram: the congruence of `wTF` is generated on valid diagrams
alone. -/
theorem cong_of_not_valid :
    ∀ d : Diagram Bool, ¬ d.Valid → (∀ d', Cong WRel foamAux d d' ↔ d = d') ∧
      ∀ x : FoamClass WRel foamAux,
        FoamClass.juxt (Quot.mk _ d) x = FoamClass.juxt (Quot.mk _ empty) x := by
  intro d h
  refine ⟨fun d' => ⟨fun hc => ?_, fun e => e ▸ Cong.refl _ _ _⟩, fun x => ?_⟩
  · rcases Cong.eq_or_valid (fun _ _ => WRel.valid) hc with e | ⟨hv, -⟩
    · exact e
    · exact absurd hv h
  · induction x using Quot.ind
    refine congrArg (Quot.mk _) ?_
    unfold properJuxt
    rw [proper_of_not_valid h, proper_of_valid valid_empty]

/-- A merging vertex and a second vertex of the same type joined by their stems, with a wen on
each of the three edges at the first vertex. -/
def twistedStem : Diagram Bool :=
  Diagram.mk 4 [true, true] 0 [(End.tangle 0, [Mark.wen], End.leg 0 2),
    (End.tangle 1, [Mark.wen], End.leg 0 1), (End.leg 0 0, [Mark.wen], End.leg 1 0),
    (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] []

/-- The foam `twistedStem` after the twisted vertex relation: the three wens are gone and the
first vertex has the other type. -/
def untwistedStem : Diagram Bool :=
  Diagram.mk 4 [false, true] 0 [(End.tangle 0, [], End.leg 0 2),
    (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
    (End.leg 1 1, [], End.tangle 2), (End.leg 1 2, [], End.tangle 3)] [] []

/-- A tuple that is not a valid diagram: one strand into the inner leg of a vertex that is not
there. -/
def danglingStrand : Diagram Bool :=
  Diagram.mk 1 [] 0 [(End.tangle 0, [], End.leg 0 1)] [] []

/-- A tuple that is not a valid diagram: a vertex whose inner edge is missing. -/
def openVertex : Diagram Bool :=
  Diagram.mk 2 [true] 0 [(End.leg 0 0, [], End.tangle 0), (End.tangle 1, [], End.leg 0 2)] [] []

/-- Why the congruence is generated on valid diagrams only. Between two tuples that are not
valid diagrams, the raw operations turn the two related foams `twistedStem` and
`untwistedStem` into two valid diagrams that no chain of relations and forgettings of
crossings joins: the stray strand takes the place of an edge at the vertex that is unzipped.
As operations on valid diagrams the same composite ignores the two tuples and gives the
unzips of the two foams. -/
theorem invalid_context :
    WRel twistedStem untwistedStem ∧ ¬ danglingStrand.Valid ∧ ¬ openVertex.Valid ∧
    (juxt (unzipAt (End.leg 0 0) (juxt danglingStrand twistedStem)) openVertex).Valid ∧
    (juxt (unzipAt (End.leg 0 0) (juxt danglingStrand untwistedStem)) openVertex).Valid ∧
    ¬ Relation.EqvGen (fun d d' : Diagram Bool => WRel d d' ∨ Forget d d')
      (juxt (unzipAt (End.leg 0 0) (juxt danglingStrand twistedStem)) openVertex)
      (juxt (unzipAt (End.leg 0 0) (juxt danglingStrand untwistedStem)) openVertex) ∧
    properJuxt (properOp (unzipAt (End.leg 0 0)) (properJuxt danglingStrand twistedStem))
      openVertex = unzipAt (End.leg 0 0) twistedStem ∧
    properJuxt (properOp (unzipAt (End.leg 0 0)) (properJuxt danglingStrand untwistedStem))
      openVertex = unzipAt (End.leg 0 0) untwistedStem := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, fun h => ?_, by decide,
    by decide⟩
  have hp := edgeParities_perm_of_eqvGen h
  have e1 : juxt (unzipAt (End.leg 0 0) (juxt danglingStrand twistedStem)) openVertex =
      Diagram.mk 7 [true] 0 [(End.tangle 1, [Mark.wen, Mark.wen], End.tangle 4),
        (End.tangle 0, [Mark.wen], End.tangle 3), (End.tangle 2, [Mark.wen], End.leg 0 1),
        (End.leg 0 0, [], End.tangle 5), (End.tangle 6, [], End.leg 0 2)] [] [] := by
    decide
  have e2 : juxt (unzipAt (End.leg 0 0) (juxt danglingStrand untwistedStem)) openVertex =
      Diagram.mk 7 [true] 0 [(End.tangle 1, [], End.tangle 4),
        (End.tangle 0, [], End.tangle 3), (End.tangle 2, [], End.leg 0 1),
        (End.leg 0 0, [], End.tangle 5), (End.tangle 6, [], End.leg 0 2)] [] [] := by
    decide
  rw [e1, e2] at hp
  revert hp
  decide

/-- Every generated diagram gives an object of `wTF`, of the kind of its skeleton. -/
theorem generated_obj {d : Diagram Bool} (h : Generated foamGen foamAux d) :
    ∃ (β : skeletonSig.Kind) (x : wTF.Obj β), x.1 = Quot.mk _ d ∧ β.1 = Quot.mk _ d :=
  ⟨⟨Quot.mk _ d, Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩, ⟨Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩, rfl, rfl⟩

/-- The skeleton of a crossing is the skeleton of two parallel strands, whatever its sign. -/
theorem kind_crossing (s : Bool) :
    (wTF.gen (Sum.inl (Sum.inl s))).1.1 = Quot.mk _ twoStrands := by
  refine Quot.sound (Cong.of _ _ (Or.inr ⟨?_, ?_⟩))
  · cases s <;> decide
  · cases s <;> decide

/-- Forgetting the crossings relates a valid diagram to its skeleton and to nothing else: the
positive crossing to two parallel strands and not to itself, and a tuple that is not a valid
diagram to nothing, not even to its own skeleton. This is what makes the kind of the positive
crossing, among the kinds of `wTF`, the class of its skeleton. -/
theorem forget_crossing :
    Forget (crossing true) twoStrands ∧ ¬ Forget (crossing true) (crossing true) ∧
    ¬ Forget (Diagram.mk 1 [] 0 [] [] [] : Diagram Bool) (Diagram.mk 1 [] 0 [] [] []) ∧
    ((wTF.gen (Sum.inl (Sum.inl true))).1 : skeletonSig.Kind).1 =
      Quot.mk _ (Diagram.skeleton (crossing true)) :=
  ⟨⟨by decide, by decide⟩, fun h => absurd h.2 (by decide), fun h => absurd h.1 (by decide),
    Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))⟩

/-- The skeleton of both crossings is the element `P` of the skeleta, the pairing of the ends
1 & 3 and 2 & 4: the wiring diagram without inputs that joins the first incoming end to the
first outgoing end and the second to the second, read as a diagram, is two parallel
strands. -/
theorem kind_crossing_eq_ofWiring (s : Bool) :
    (wTF.gen (Sum.inl (Sum.inl s))).1.1 = Quot.mk _ (Diagram.ofWiring
      (WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide) :
        WiringDiagram [] [false, false, true, true])) :=
  (kind_crossing s).trans (congrArg (Quot.mk _) (by decide))

/-- Forgetting the crossings keeps the wens: the skeleton of the diagram of the wen is this
diagram, not a bare strand, and the skeleton of a crossing with a wen on its upper strand is
two strands with a wen on the first. -/
theorem skeleton_values : (genRep (Sum.inr ())).1.skeleton = (wen : Diagram Bool) ∧
    (wen : Diagram Bool) ≠ strand ∧ (crossingRep true).1.skeleton = twoStrands ∧
    (wenCrossing true true true).skeleton = (Diagram.mk 4 [] 0
      [(End.tangle 0, [Mark.wen], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] [] :
      Diagram Bool) := by
  decide

/-- The wiring diagram that composes two tangles on two strands. -/
def compose : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 8, 9, 6, 7, 2, 3] 0 (by decide)

/-- The operation of `wTF` that composes two objects with the skeleta of the positive and of
the negative crossing. -/
def composeOp : skeletonSig.Op :=
  Sum.inl (⟨_, _, compose⟩,
    [(wTF.gen (Sum.inl (Sum.inl true))).1, (wTF.gen (Sum.inl (Sum.inl false))).1])

/-- The inputs of the composition have the two listed kinds, and the kind of its output is
the action of the wiring diagram on their disjoint union. -/
theorem skeletonSig_composeOp :
    skeletonSig.dom composeOp =
      [(wTF.gen (Sum.inl (Sum.inl true))).1, (wTF.gen (Sum.inl (Sum.inl false))).1] ∧
    (skeletonSig.cod composeOp).1 =
      Quot.mk _ (act compose [crossing true, crossing false]) :=
  ⟨rfl, rfl⟩

/-- The positive crossing followed by the negative crossing, as an object of `wTF`. -/
def crossingPair : wTF.Obj (skeletonSig.cod composeOp) :=
  wTF.op composeOp
    (pair (wTF.gen (Sum.inl (Sum.inl true))).2 (wTF.gen (Sum.inl (Sum.inl false))).2)

/-- The diagram of the composition: the first strand passes twice over the second. -/
theorem act_compose :
    ((crossingRep true).act₂ compose (crossingRep false)).1 = twice true false := by
  decide

/-- In `wTF` the positive crossing followed by the negative crossing is the class of two
parallel strands: the second Reidemeister move. -/
theorem crossingPair_val : crossingPair.1 = Quot.mk _ twoStrands :=
  class_eq_of_wRel (by decide)

/-- An auxiliary operation of `wTF` has one input, of the kind it is applied to, and the kind
of its output is its value on that kind: on the skeleton of a valid diagram `d`, the skeleton
of its value on `d`. -/
theorem skeletonSig_aux (i : End ⊕ End ⊕ End) (β : skeletonSig.Kind) :
    skeletonSig.dom (Sum.inr (i, β)) = [β] ∧
    ∀ d : Diagram Bool, d.Valid → β.1 = Quot.mk _ d →
      (skeletonSig.cod (Sum.inr (i, β))).1 = Quot.mk _ (foamAux i d) := by
  refine ⟨rfl, fun d hd h => ?_⟩
  change Skeleton.aux i β.1 = _
  rw [h]
  exact congrArg (Quot.mk _) (properOp_of_valid hd (valid_foamAux hd i))

/-- The wiring diagram that joins a merging vertex to a splitting vertex along their stems. -/
def joinStems : WiringDiagram [[false, false, true], [false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 9, 8, 0, 1, 7, 6, 3, 2] 0 (by decide)

/-- The operation of `wTF` that joins the two drawn vertices along their stems. -/
def joinOp : skeletonSig.Op :=
  Sum.inl (⟨_, _, joinStems⟩, [(wTF.gen (drawn true)).1,
    (wTF.gen (drawn false)).1])

/-- The two drawn vertices joined along their stems, as an object of `wTF`. -/
def joined : wTF.Obj (skeletonSig.cod joinOp) :=
  wTF.op joinOp (pair (wTF.gen (drawn true)).2
    (wTF.gen (drawn false)).2)

/-- The stem leaves the drawn vertex of type `true` and enters the one of type `false`: the
two stems can be joined, the result is a foam with a vertex of type `true` and a vertex of
type `false` joined by an edge between their stems, and the unzip of this edge gives two
parallel strands. -/
theorem unzip_genRep :
    unzipAt (End.leg 0 0) ((genRep (drawn true)).act₂ joinStems
      (genRep (drawn false))).1 = twoStrands ∧
    ((genRep (drawn true)).act₂ joinStems (genRep (drawn false))).1 =
      Diagram.mk 4 [true, false] 0 [(End.tangle 0, [], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.leg 1 0),
        (End.leg 1 1, [], End.tangle 3), (End.leg 1 2, [], End.tangle 2)] [] [] := by
  decide

/-- The unzip of the stem between the two generating vertices, as an operation of `wTF`,
gives the class of two parallel strands. -/
theorem unzip_joined :
    (wTF.op (Sum.inr (Sum.inr (Sum.inl (End.leg 0 0)), skeletonSig.cod joinOp))
      (single joined)).1 = Quot.mk _ twoStrands :=
  congrArg (Quot.mk _) unzip_genRep.1

/-- The wiring diagram `joinStems` with its two inputs in the other order. -/
def joinStemsSwap : WiringDiagram [[false, true, true], [false, false, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [7, 8, 6, 5, 9, 3, 2, 0, 1, 4] 0 (by decide)

/-- The diagram with the numbers `a` and `b` of two vertices exchanged. -/
def swapVertices (a b : ℕ) (d : Diagram Bool) : Diagram Bool :=
  (d.mapEnds (End.map id (fun v => if v = a then b else if v = b then a else v) id)).setVertices
    ((List.range d.vertices.length).map fun i =>
      d.vertices.getD (if i = a then b else if i = b then a else i) true)

/-- The diagram with the numbers `a` and `b` of two caps exchanged. -/
def swapCaps (a b : ℕ) (d : Diagram Bool) : Diagram Bool :=
  d.mapEnds (End.map id id fun c => if c = a then b else if c = b then a else c)

/-- The end of a strand after the exchange of the numbers of two caps. -/
abbrev swapCapEnd (a b : ℕ) : End → End :=
  End.map id id fun c => if c = a then b else if c = b then a else c

/-- The exchange of two consecutive blocks of numbers, the first with `n₁` numbers: a number of
the first block is moved behind the `n₂` numbers of the second block, and a number of the
second block comes to the front. -/
def moveBlock (n₁ n₂ k : ℕ) : ℕ :=
  if k < n₁ then k + n₂ else k - n₁

/-- The disjoint union of `d₁` and `d₂` with its tangle ends, vertices, caps and crossings
renumbered by the exchange of the two blocks of numbers, so that the numbers of `d₂` come
first; the types of the vertices and the signs of the crossings are listed in the new order. -/
def juxtMoved (d₁ d₂ : Diagram Bool) : Diagram Bool :=
  ((((juxt d₁ d₂).mapEnds (End.map (moveBlock d₁.ends d₂.ends)
    (moveBlock d₁.vertices.length d₂.vertices.length) (moveBlock d₁.caps d₂.caps))).mapMarks
    (Mark.map (moveBlock d₁.chords.length d₂.chords.length))).setVertices
    (d₂.vertices ++ d₁.vertices)).setChords (d₂.chords ++ d₁.chords)

/-- The order of the inputs is a numbering: the disjoint union of two valid diagrams `d₁` and
`d₂` taken in the other order is, as a diagram on a skeleton, their disjoint union renumbered
by the exchange of the two blocks of numbers. The renumbered diagram is therefore valid, the
first relation of orientable w-tangled foams, equality of diagrams on a skeleton, relates the
two, and the union in the other order has the object and the kind of the renumbered union, in
`wTF` and in `wTFo`. -/
theorem juxt_other_order {d₁ d₂ : Diagram Bool} (h₁ : d₁.Valid) (h₂ : d₂.Valid) :
    Same (juxt d₂ d₁) (juxtMoved d₁ d₂) ∧ ORel (juxt d₂ d₁) (juxtMoved d₁ d₂) ∧
    (Quot.mk _ (juxt d₂ d₁) : FoamClass WRel foamAux) = Quot.mk _ (juxtMoved d₁ d₂) ∧
    (Quot.mk _ (juxt d₂ d₁) : Skeleton WRel foamAux) = Quot.mk _ (juxtMoved d₁ d₂) ∧
    (Quot.mk _ (juxt d₂ d₁) : FoamClass ORel ofoamAux) = Quot.mk _ (juxtMoved d₁ d₂) ∧
    (Quot.mk _ (juxt d₂ d₁) : Skeleton ORel ofoamAux) = Quot.mk _ (juxtMoved d₁ d₂) := by
  have h : Same (juxt d₂ d₁) (juxtMoved d₁ d₂) :=
    Diagram.juxt_comm h₁ d₂ (t := moveBlock d₁.ends d₂.ends)
      (g := moveBlock d₁.vertices.length d₂.vertices.length) (h := moveBlock d₁.caps d₂.caps)
      (c := moveBlock d₁.chords.length d₂.chords.length)
      (fun k hk => by simp [moveBlock, hk]) (fun k => by simp [moveBlock])
      (fun k hk => by simp [moveBlock, hk]) (fun k => by simp [moveBlock])
      (fun k hk => by simp [moveBlock, hk]) (fun k => by simp [moveBlock])
      (fun k hk => by simp [moveBlock, hk]) (fun k => by simp [moveBlock])
  have ho : ORel (juxt d₂ d₁) (juxtMoved d₁ d₂) :=
    ⟨Valid.juxt h₂ h₁, h.valid (Valid.juxt h₂ h₁), Or.inl h⟩
  exact ⟨h, ho, Quot.sound (Cong.of _ _ (Or.inl ho)), Quot.sound (Cong.of _ _ (Or.inl (Or.inl ho))),
    Quot.sound (Cong.of _ _ ho), Quot.sound (Cong.of _ _ (Or.inl ho))⟩

/-- An instance through a wiring diagram: the vertices of a foam are numbered in the order of
the inputs of the wiring diagram that builds it. With its two inputs in the other order, and
its input points exchanged accordingly, the wiring diagram `joinStems` gives the same diagram
on the skeleton with the numbers of its two vertices exchanged. -/
theorem act_joinStemsSwap :
    ORel (act joinStemsSwap [vertex false, vertex true])
      (swapVertices 0 1 (act joinStems [vertex true, vertex false])) := by
  decide

/-- The diagram with its vertices renumbered by `g` and its caps by `h`: the vertex `v` becomes
the vertex `g v` and the cap `c` the cap `h c`. The types of the vertices are listed in the new
order when `g` is an involution of the numbers of the vertices. -/
def renumbered (g h : ℕ → ℕ) (d : Diagram Bool) : Diagram Bool :=
  (d.mapEnds (End.map id g h)).setVertices
    ((List.range d.vertices.length).map fun i => d.vertices.getD (g i) true)

/-- The two ends of a path in the skeleton are connected. -/
theorem conn_of_isPath {d : Diagram Bool} :
    ∀ {l : List (Strand × Bool)} {a b : End}, IsPath d a l b → d.Conn a b
  | [], a, b, h => by
    cases (show a = b from h)
    exact ⟨false, Walk.nil a⟩
  | (s, true) :: l, a, b, h => by
    obtain ⟨hs, rfl, h'⟩ := h
    obtain ⟨q, hw⟩ := conn_of_isPath h'
    have hpoint : ∀ ε : End, point ε = ε.root := fun ε => by
      induction ε using End.cases' <;> rfl
    rw [hpoint] at hw ⊢
    exact ⟨_, Walk.fwd hs hw⟩
  | (s, false) :: l, a, b, h => by
    obtain ⟨hs, rfl, h'⟩ := h
    obtain ⟨q, hw⟩ := conn_of_isPath h'
    have hpoint : ∀ ε : End, point ε = ε.root := fun ε => by
      induction ε using End.cases' <;> rfl
    rw [hpoint] at hw ⊢
    exact ⟨_, Walk.bwd hs hw⟩

/-- The numbers of the vertices and caps of a foam are determined by its kind. Let `x` and `y`
be objects of one kind of `wTF`, let `x` be the class of a valid diagram in which every vertex
and every cap is joined to a tangle end by a path in the skeleton, and let `y` be the class of
this diagram with its vertices and caps renumbered in any way. Then the renumbered diagram is
the diagram, and `y` is `x`: a kind does not hold such a foam once for each numbering. -/
theorem numbering_unique {β : skeletonSig.Kind} (x y : wTF.Obj β) {d : Diagram Bool}
    (hd : d.Valid) (g h : ℕ → ℕ) (hx : x.1 = Quot.mk _ d)
    (hy : y.1 = Quot.mk _ (renumbered g h d))
    (hv : ∀ v < d.vertices.length, ∃ i l, IsPath d (End.tangle i) l (End.leg v 0))
    (hk : ∀ k < d.caps, ∃ i l, IsPath d (End.tangle i) l (End.cap k)) :
    renumbered g h d = d ∧ x = y := by
  have e : renumbered g h d = d := by
    by_contra hne
    refine hne (renumber_eq_self_of_skeleton_eq hd ?_
      (fun v hlt => (hv v hlt).imp fun _ ⟨_, hl⟩ => conn_of_isPath hl)
      fun k hlt => (hk k hlt).imp fun _ ⟨_, hl⟩ => conn_of_isPath hl)
    have e := y.2.2.trans x.2.2.symm
    rw [hy, hx] at e
    exact e
  exact ⟨e, Subtype.ext (hx.trans (by rw [hy, e]))⟩

/-- The same for `wTFo`: the numbers of the vertices and caps of an orientable foam whose
vertices and caps are joined to tangle ends are determined by its kind. -/
theorem oNumbering_unique {β : oSkeletonSig.Kind} (x y : wTFo.Obj β) {d : Diagram Bool}
    (hd : d.Valid) (g h : ℕ → ℕ) (hx : x.1 = Quot.mk _ d)
    (hy : y.1 = Quot.mk _ (renumbered g h d))
    (hv : ∀ v < d.vertices.length, ∃ i l, IsPath d (End.tangle i) l (End.leg v 0))
    (hk : ∀ k < d.caps, ∃ i l, IsPath d (End.tangle i) l (End.cap k)) :
    renumbered g h d = d ∧ x = y := by
  have e : renumbered g h d = d := by
    by_contra hne
    refine hne (renumber_eq_self_of_skeleton_eq_orientable hd ?_
      (fun v hlt => (hv v hlt).imp fun _ ⟨_, hl⟩ => conn_of_isPath hl)
      fun k hlt => (hk k hlt).imp fun _ ⟨_, hl⟩ => conn_of_isPath hl)
    have e := y.2.2.trans x.2.2.symm
    rw [hy, hx] at e
    exact e
  exact ⟨e, Subtype.ext (hx.trans (by rw [hy, e]))⟩

/-- The vertices keep their numbers under the relations, because the operations name an edge
by an end. The foam `stemFoam true false [] [] []` with the numbers of its two vertices
exchanged is a valid diagram that no relation relates to it. In it the end that named the
inner edge of the first vertex names the inner edge of the second: the switch at this end of
the renumbered foam is the renumbering of the switch of another edge of the foam, and the two
switches of the foam differ already in the directions of the tangle ends. A relation between
a foam and its renumbering would therefore identify the switches of two different edges. -/
theorem vertices_numbered :
    (swapVertices 0 1 (stemFoam true false [] [] [])).Valid ∧
    ¬ ORel (stemFoam true false [] [] []) (swapVertices 0 1 (stemFoam true false [] [] [])) ∧
    ¬ WRel (stemFoam true false [] [] []) (swapVertices 0 1 (stemFoam true false [] [] [])) ∧
    switchEdge (End.leg 0 1) (swapVertices 0 1 (stemFoam true false [] [] [])) =
      swapVertices 0 1 (switchEdge (End.leg 1 1) (stemFoam true false [] [] [])) ∧
    (switchEdge (End.leg 0 1) (stemFoam true false [] [] [])).boundary =
      [false, true, true, true, false, true] ∧
    (switchEdge (End.leg 1 1) (stemFoam true false [] [] [])).boundary =
      [false, false, false, true, false, true] := by
  decide

/-- Renumbering the vertices is a symmetry of the presentation, not a relation: exchanging the
numbers of two vertices of a diagram carries every relation of orientable w-tangled foams, and
of w-tangled foams, to a relation between the renumbered diagrams, likewise the forgetting of
the crossings, by which the kinds are defined, and it commutes with the operations: with the
switch of the edge at an end and with the deletion of a long strand, at the renamed end; with
wenjugation; with the action of every wiring diagram; and with disjoint unions on either side,
the two numbers being shifted by the number of vertices of a valid diagram `e` that stands on
the left. For the unzips see `unzips_swapSucc`. -/
theorem rel_swapVertices {d d' : Diagram Bool} {a b : ℕ} (ha : a < d.vertices.length)
    (hb : b < d.vertices.length) :
    (ORel d d' → ORel (swapVertices a b d) (swapVertices a b d')) ∧
    (WRel d d' → WRel (swapVertices a b d) (swapVertices a b d')) ∧
    (Forget d d' → Forget (swapVertices a b d) (swapVertices a b d')) ∧
    (∀ ε, switchEdge (End.map id (fun v => if v = a then b else if v = b then a else v) id ε)
      (swapVertices a b d) = swapVertices a b (switchEdge ε d)) ∧
    (∀ ε, Diagram.delete (End.map id (fun v => if v = a then b else if v = b then a else v) id ε)
      (swapVertices a b d) = swapVertices a b (Diagram.delete ε d)) ∧
    wenjugate (swapVertices a b d) = swapVertices a b (wenjugate d) ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      rewire D (swapVertices a b d) = swapVertices a b (rewire D d)) ∧
    (∀ e : Diagram Bool, juxt (swapVertices a b d) e = swapVertices a b (juxt d e)) ∧
    ∀ e : Diagram Bool, e.Valid → juxt e (swapVertices a b d) =
      swapVertices (a + e.vertices.length) (b + e.vertices.length) (juxt e d) := by
  have hf : Function.Injective (End.map id (Equiv.swap a b) id) :=
    End.map_injective Function.injective_id (Equiv.swap a b).injective Function.injective_id
  refine ⟨ORel.renumber (g := Equiv.swap a b) (h := id) (Equiv.swap_apply_self a b)
      (fun _ hk => swap_lt ha hb hk) (fun _ => rfl) (fun _ hk => hk),
    WRel.renumber (g := Equiv.swap a b) (h := id) (Equiv.swap_apply_self a b)
      (fun _ hk => swap_lt ha hb hk) (fun _ => rfl) (fun _ hk => hk),
    fun hF => ?_,
    fun ε => switch_renumber (g := Equiv.swap a b) (h := id) hf not ε d,
    fun ε => delete_renumber hf ε d,
    wenjugate_renumber (g := Equiv.swap a b) (h := id) fun _ hk => swap_lt ha hb hk,
    fun ins out D => rewire_renumber hf D d,
    fun e => juxt_renumber_left (g := Equiv.swap a b) (h := id) (fun k hk => ?_)
      (fun _ hk => swap_lt ha hb hk) (fun _ _ => rfl) e,
    fun e he => juxt_renumber_right (g := Equiv.swap a b) (h := id) he
      (g' := Equiv.swap (a + e.vertices.length) (b + e.vertices.length)) (h' := id)
      (fun k hk => ?_) (fun k => ?_) (fun _ _ => rfl) (fun _ => rfl)⟩
  · obtain ⟨hv, rfl⟩ := hF
    refine ⟨Diagram.Valid.renumber (g := Equiv.swap a b) (h := id) hv
      (Equiv.swap_apply_self a b) (fun _ hk => swap_lt ha hb hk) (fun _ => rfl)
      (fun _ hk => hk), ?_⟩
    simp only [swapVertices, Diagram.skeleton, Diagram.mapEnds, Diagram.setVertices,
      Diagram.setStrands, Diagram.mk, Diagram.ends, Diagram.vertices, Diagram.caps,
      Diagram.strands, Diagram.loops, Diagram.chords, List.map_map, Function.comp_def]
    rfl
  · exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  · simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- Likewise for the caps: exchanging the numbers of two caps carries relations to relations,
the forgetting of the crossings to itself, and commutes with the switch and the deletion at
the renamed end, with wenjugation, with the action of every wiring diagram and with disjoint
unions on either side. So the choice of the cap numbers in the disc unzip changes its result
by a renumbering that respects the relations and moves the ends by which the operations name
the edges. For the unzips see `unzips_swapCaps`. -/
theorem rel_swapCaps {d d' : Diagram Bool} {a b : ℕ} (ha : a < d.caps) (hb : b < d.caps) :
    (ORel d d' → ORel (swapCaps a b d) (swapCaps a b d')) ∧
    (WRel d d' → WRel (swapCaps a b d) (swapCaps a b d')) ∧
    (Forget d d' → Forget (swapCaps a b d) (swapCaps a b d')) ∧
    (∀ ε, switchEdge (End.map id id (fun c => if c = a then b else if c = b then a else c) ε)
      (swapCaps a b d) = swapCaps a b (switchEdge ε d)) ∧
    (∀ ε, Diagram.delete (End.map id id (fun c => if c = a then b else if c = b then a else c) ε)
      (swapCaps a b d) = swapCaps a b (Diagram.delete ε d)) ∧
    wenjugate (swapCaps a b d) = swapCaps a b (wenjugate d) ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      rewire D (swapCaps a b d) = swapCaps a b (rewire D d)) ∧
    (∀ e : Diagram Bool, juxt (swapCaps a b d) e = swapCaps a b (juxt d e)) ∧
    ∀ e : Diagram Bool, e.Valid → juxt e (swapCaps a b d) =
      swapCaps (a + e.caps) (b + e.caps) (juxt e d) := by
  have hf : Function.Injective (End.map id id (Equiv.swap a b)) :=
    End.map_injective Function.injective_id Function.injective_id (Equiv.swap a b).injective
  have e : ∀ (a b : ℕ) (x : Diagram Bool), swapCaps a b x = x.renumber id (Equiv.swap a b) :=
    fun a b x => (renumber_id_left (Equiv.swap a b) x).symm
  refine ⟨?_, ?_, fun hF => ?_, fun ε => ?_, fun ε => ?_, rfl, fun ins out D => ?_,
    fun x => ?_, fun x hx => ?_⟩
  · rw [e, e]
    exact ORel.renumber (fun _ => rfl) (fun _ hk => hk) (Equiv.swap_apply_self a b)
      (fun _ hk => swap_lt ha hb hk)
  · rw [e, e]
    exact WRel.renumber (fun _ => rfl) (fun _ hk => hk) (Equiv.swap_apply_self a b)
      (fun _ hk => swap_lt ha hb hk)
  · obtain ⟨hv, rfl⟩ := hF
    refine ⟨?_, ?_⟩
    · rw [e]
      exact Diagram.Valid.renumber (g := id) (h := Equiv.swap a b) hv (fun _ => rfl)
        (fun _ hk => hk) (Equiv.swap_apply_self a b) (fun _ hk => swap_lt ha hb hk)
    · simp only [swapCaps, Diagram.skeleton, Diagram.mapEnds, Diagram.setStrands, Diagram.mk,
        Diagram.ends, Diagram.vertices, Diagram.caps, Diagram.strands, Diagram.loops,
        Diagram.chords, List.map_map, Function.comp_def]
      rfl
  · rw [e, e]
    exact switch_renumber (g := id) (h := Equiv.swap a b) hf not ε d
  · rw [e, e]
    exact delete_renumber hf ε d
  · rw [e, e]
    exact rewire_renumber hf D d
  · rw [e, e]
    exact juxt_renumber_left (g := id) (h := Equiv.swap a b) (fun _ _ => rfl) (fun _ hk => hk)
      (fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) x
  · rw [e, e]
    refine juxt_renumber_right (g := id) (h := Equiv.swap a b) hx (g' := id)
      (h' := Equiv.swap (a + x.caps) (b + x.caps)) (fun _ _ => rfl) (fun _ => rfl)
      (fun k hk => Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)) (fun k => ?_)
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega

/-- A vertex beside the foam `stemFoam true false [] [] []`, whose two vertices are numbered
after it. -/
def stemBeside : Diagram Bool :=
  juxt (vertex true) (stemFoam true false [] [] [])

/-- The unzip and the numbers of the vertices, in the foam `stemBeside`, where the unzip of the
stem removes its two vertices: with the numbers of the vertex that remains and of the first
vertex of the stem exchanged, and with the numbers of the two vertices of the stem exchanged,
the unzip at the renamed stem end is the same diagram. -/
theorem unzip_swapVertices :
    (unzip (End.leg 1 0) stemBeside).vertices = [true] ∧
    unzip (End.leg 0 0) (swapVertices 0 1 stemBeside) = unzip (End.leg 1 0) stemBeside ∧
    unzip (End.leg 2 0) (swapVertices 1 2 stemBeside) = unzip (End.leg 1 0) stemBeside := by
  decide

/-- A vertex whose stem runs into the cap `1`, beside a capped strand with the cap `0`. -/
def discBeside : Diagram Bool :=
  Diagram.mk 3 [true] 2 [(End.tangle 0, [], End.cap 0), (End.tangle 1, [], End.leg 0 2),
    (End.tangle 2, [], End.leg 0 1), (End.leg 0 0, [], End.cap 1)] [] []

/-- The disc unzip and the numbers of the caps, in the foam `discBeside`, a valid diagram: the
copy that continues the inner edge keeps the cap `1` and the other copy gets the new cap `2`;
and the disc unzip of the foam with the numbers of its two caps exchanged is the disc unzip
with these two numbers exchanged, the new cap being numbered last in both. -/
theorem discUnzip_swapCaps :
    discBeside.Valid ∧
    discUnzip (End.leg 0 0) discBeside = Diagram.mk 3 [] 3 [(End.tangle 1, [], End.cap 2),
      (End.tangle 2, [], End.cap 1), (End.tangle 0, [], End.cap 0)] [] [] ∧
    discUnzip (End.leg 0 0) (swapCaps 0 1 discBeside) =
      swapCaps 0 1 (discUnzip (End.leg 0 0) discBeside) := by
  decide

/-- The caps keep their numbers under the relations, because the operations name an edge by
an end. The foam `discBeside` with the numbers of its two caps exchanged is a valid diagram
that no relation relates to it. In it the end that named the capped strand names the capped
stem: the switch at this end of the renumbered foam is the renumbering of the switch of the
other capped edge of the foam, and the two switches of the foam differ already in the
directions of the tangle ends. A relation between a foam and its renumbering would therefore
identify the switches of two different edges. -/
theorem caps_numbered :
    (swapCaps 0 1 discBeside).Valid ∧
    ¬ ORel discBeside (swapCaps 0 1 discBeside) ∧
    ¬ WRel discBeside (swapCaps 0 1 discBeside) ∧
    switchEdge (End.cap 0) (swapCaps 0 1 discBeside) =
      swapCaps 0 1 (switchEdge (End.cap 1) discBeside) ∧
    (switchEdge (End.cap 0) discBeside).boundary = [true, false, false] ∧
    (switchEdge (End.cap 1) discBeside).boundary = [false, false, false] := by
  decide

/-- The unzips and the numbers of the caps, in general: exchanging the numbers of two caps of a
valid diagram commutes with the unzip, with the disc unzip and with the unzip of either sort,
which is the auxiliary operation of `wTF`, each taken at the renamed end. The unzip of an edge
between two vertices does not touch the caps; the disc unzip numbers its new cap last in both
diagrams. -/
theorem unzips_swapCaps {d : Diagram Bool} (hd : d.Valid) {a b : ℕ} (ha : a < d.caps)
    (hb : b < d.caps) (ε : End) :
    unzip (End.map id id (fun c => if c = a then b else if c = b then a else c) ε)
      (swapCaps a b d) = swapCaps a b (unzip ε d) ∧
    discUnzip (End.map id id (fun c => if c = a then b else if c = b then a else c) ε)
      (swapCaps a b d) = swapCaps a b (discUnzip ε d) ∧
    unzipAt (End.map id id (fun c => if c = a then b else if c = b then a else c) ε)
      (swapCaps a b d) = swapCaps a b (unzipAt ε d) := by
  have e : ∀ x : Diagram Bool, swapCaps a b x = x.renumber id (Equiv.swap a b) :=
    fun x => (renumber_id_left (Equiv.swap a b) x).symm
  have hh : ∀ k, Equiv.swap a b (Equiv.swap a b k) = k := Equiv.swap_apply_self a b
  rw [e, e, e, e]
  refine ⟨?_, ?_, unzipAt_renumber_caps hd ha hb ε⟩
  · rcases unzip_renumber_cases (g := id) (h := Equiv.swap a b) hd (Or.inl rfl) hh ε with
      ⟨h1, h2⟩ | ⟨-, g', -, hg', h2⟩
    · rw [h1]
      exact h2
    · rw [hg' rfl] at h2
      exact h2
  · obtain ⟨g', -, hg', h2⟩ := discUnzip_renumber_cases (g := id) (h := Equiv.swap a b) hd
      (Or.inl rfl) hh (Equiv.swap_apply_of_ne_of_ne (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)) ε
    rw [hg' rfl] at h2
    exact h2

/-- The name of the end `ε` after the numbers `k` and `k + 1` of two consecutive vertices are
exchanged. -/
def swapSuccEnd (k : ℕ) (ε : End) : End :=
  End.map id (fun v => if v = k then k + 1 else if v = k + 1 then k else v) id ε

/-- The unzips and the numbers of the vertices, in general. An unzip removes two vertices, a
disc unzip one, and the vertices that remain are numbered anew in the order of their old
numbers. So when the numbers of two consecutive vertices of a valid diagram are exchanged, the
unzip at the renamed end is the unzip of the diagram itself, if one of the two vertices is
removed, and otherwise the unzip of the diagram with the numbers of two consecutive vertices
exchanged; likewise for the disc unzip and for the unzip of either sort, the auxiliary
operation of `wTF`. Exchanges of consecutive numbers generate all renumberings of the
vertices. -/
theorem unzips_swapSucc {d : Diagram Bool} (hd : d.Valid) {k : ℕ}
    (hk : k + 1 < d.vertices.length) (ε : End) :
    (unzip (swapSuccEnd k ε) (swapVertices k (k + 1) d) = unzip ε d ∨
      ∃ j, j + 1 < (unzip ε d).vertices.length ∧
        unzip (swapSuccEnd k ε) (swapVertices k (k + 1) d) =
          swapVertices j (j + 1) (unzip ε d)) ∧
    (discUnzip (swapSuccEnd k ε) (swapVertices k (k + 1) d) = discUnzip ε d ∨
      ∃ j, j + 1 < (discUnzip ε d).vertices.length ∧
        discUnzip (swapSuccEnd k ε) (swapVertices k (k + 1) d) =
          swapVertices j (j + 1) (discUnzip ε d)) ∧
    (unzipAt (swapSuccEnd k ε) (swapVertices k (k + 1) d) = unzipAt ε d ∨
      ∃ j, j + 1 < (unzipAt ε d).vertices.length ∧
        unzipAt (swapSuccEnd k ε) (swapVertices k (k + 1) d) =
          swapVertices j (j + 1) (unzipAt ε d)) := by
  have hg : IsAdjacentSwap d.vertices.length (Equiv.swap k (k + 1)) := Or.inr ⟨k, hk, rfl⟩
  refine ⟨?_, ?_, unzipAt_renumber_succ hd hk ε⟩
  · rcases unzip_renumber_cases (g := Equiv.swap k (k + 1)) (h := id) hd hg (fun _ => rfl) ε
      with ⟨h1, h2⟩ | ⟨-, g', hg', -, h2⟩
    · exact Or.inr ⟨k, by rw [h1]; exact hk, by rw [h1]; exact h2⟩
    · rcases hg' with rfl | ⟨j, hj, rfl⟩
      · rw [renumber_id] at h2
        exact Or.inl h2
      · exact Or.inr ⟨j, hj, h2⟩
  · obtain ⟨g', hg', -, h2⟩ := discUnzip_renumber_cases (g := Equiv.swap k (k + 1)) (h := id)
      hd hg (fun _ => rfl) rfl ε
    rcases hg' with rfl | ⟨j, hj, rfl⟩
    · rw [renumber_id] at h2
      exact Or.inl h2
    · exact Or.inr ⟨j, hj, h2⟩

/-- Renumbering the vertices is a symmetry of `wTF`, on its classes. For a valid diagram `d` and
two of its vertices, exchange their numbers: diagrams joined by relations go to one class, and
the switch and the deletion at the renamed end, the action of every wiring diagram and the
disjoint union with every valid diagram send the renumbered class to the class of the renumbered
result. For the unzips see `class_unzip_renumbered`. So a foam in two numberings is one foam
named in two ways, and the numbers serve only to name the edges. -/
theorem class_swapVertices {d : Diagram Bool} (hd : d.Valid) {a b : ℕ}
    (ha : a < d.vertices.length) (hb : b < d.vertices.length) :
    (∀ d', Relation.EqvGen WRel d d' → (Quot.mk _ (swapVertices a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapVertices a b d')) ∧
    (∀ ε, FoamClass.aux (Sum.inl (End.map id (fun v => if v = a then b else if v = b then a else v)
        id ε)) (Quot.mk _ (swapVertices a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapVertices a b (switchEdge ε d))) ∧
    (∀ ε, FoamClass.aux (Sum.inr (Sum.inr (End.map id
        (fun v => if v = a then b else if v = b then a else v) id ε)))
        (Quot.mk _ (swapVertices a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapVertices a b (Diagram.delete ε d))) ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      FoamClass.rewire D (Quot.mk _ (swapVertices a b d) : FoamClass WRel foamAux) =
        Quot.mk _ (swapVertices a b (rewire D d))) ∧
    ∀ e : Diagram Bool, e.Valid →
      FoamClass.juxt (Quot.mk _ (swapVertices a b d) : FoamClass WRel foamAux) (Quot.mk _ e) =
        Quot.mk _ (swapVertices a b (juxt d e)) := by
  have hv : (swapVertices a b d).Valid := Diagram.Valid.renumber (g := Equiv.swap a b) (h := id)
    hd (Equiv.swap_apply_self a b) (fun _ hk => swap_lt ha hb hk) (fun _ => rfl) (fun _ hk => hk)
  have hr := rel_swapVertices (d := d) (d' := d) ha hb
  refine ⟨fun d' h => ?_, fun ε => congrArg (Quot.mk _) ?_, fun ε => congrArg (Quot.mk _) ?_,
    fun ins out D => congrArg (Quot.mk _) ?_, fun e he => congrArg (Quot.mk _) ?_⟩
  · have key : ∀ x y : Diagram Bool, Relation.EqvGen WRel x y →
        y.vertices.length = x.vertices.length ∧ (a < x.vertices.length → b < x.vertices.length →
          (Quot.mk _ (swapVertices a b x) : FoamClass WRel foamAux) =
            Quot.mk _ (swapVertices a b y)) := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        exact ⟨h.counts_eq.2.1,
          fun ha hb => class_eq_of_wRel ((rel_swapVertices ha hb).2.1 h)⟩
      | refl x => exact ⟨rfl, fun _ _ => rfl⟩
      | symm x y _ ih =>
        exact ⟨ih.1.symm, fun ha hb => (ih.2 (ih.1 ▸ ha) (ih.1 ▸ hb)).symm⟩
      | trans x y z _ _ ih ih' =>
        exact ⟨ih'.1.trans ih.1,
          fun ha hb => (ih.2 ha hb).trans (ih'.2 (ih.1.symm ▸ ha) (ih.1.symm ▸ hb))⟩
    exact (key d d' h).2 ha hb
  · rw [← hr.2.2.2.1 ε]
    exact properOp_of_valid hv (valid_foamAux hv (Sum.inl _))
  · rw [← hr.2.2.2.2.1 ε]
    exact properOp_of_valid hv (valid_foamAux hv (Sum.inr (Sum.inr _)))
  · rw [← hr.2.2.2.2.2.2.1 ins out D]
    exact properOp_of_valid hv (hv.rewire D)
  · rw [← hr.2.2.2.2.2.2.2.1 e]
    exact properJuxt_of_valid hv he

/-- Renumbering the caps is a symmetry of `wTF`, on its classes, in the same way, and here also
for the unzips and for the disjoint union. -/
theorem class_swapCaps {d : Diagram Bool} (hd : d.Valid) {a b : ℕ} (ha : a < d.caps)
    (hb : b < d.caps) :
    (∀ d', Relation.EqvGen WRel d d' → (Quot.mk _ (swapCaps a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapCaps a b d')) ∧
    (∀ ε, FoamClass.aux (Sum.inl (swapCapEnd a b ε))
        (Quot.mk _ (swapCaps a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapCaps a b (switchEdge ε d))) ∧
    (∀ ε, FoamClass.aux (Sum.inr (Sum.inl (swapCapEnd a b ε)))
        (Quot.mk _ (swapCaps a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapCaps a b (unzipAt ε d))) ∧
    (∀ ε, FoamClass.aux (Sum.inr (Sum.inr (swapCapEnd a b ε)))
        (Quot.mk _ (swapCaps a b d) : FoamClass WRel foamAux) =
      Quot.mk _ (swapCaps a b (Diagram.delete ε d))) ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      FoamClass.rewire D (Quot.mk _ (swapCaps a b d) : FoamClass WRel foamAux) =
        Quot.mk _ (swapCaps a b (rewire D d))) ∧
    ∀ e : Diagram Bool, e.Valid →
      FoamClass.juxt (Quot.mk _ (swapCaps a b d) : FoamClass WRel foamAux) (Quot.mk _ e) =
        Quot.mk _ (swapCaps a b (juxt d e)) := by
  have hv : (swapCaps a b d).Valid := by
    rw [show swapCaps a b d = d.renumber id (Equiv.swap a b) from
      (renumber_id_left (Equiv.swap a b) d).symm]
    exact Diagram.Valid.renumber hd (fun _ => rfl) (fun _ hk => hk) (Equiv.swap_apply_self a b)
      (fun _ hk => swap_lt ha hb hk)
  have hr := rel_swapCaps (d := d) (d' := d) ha hb
  refine ⟨fun d' h => ?_, fun ε => congrArg (Quot.mk _) ?_, fun ε => congrArg (Quot.mk _) ?_,
    fun ε => congrArg (Quot.mk _) ?_, fun ins out D => congrArg (Quot.mk _) ?_,
    fun e he => congrArg (Quot.mk _) ?_⟩
  · have key : ∀ x y : Diagram Bool, Relation.EqvGen WRel x y →
        y.caps = x.caps ∧ (a < x.caps → b < x.caps →
          (Quot.mk _ (swapCaps a b x) : FoamClass WRel foamAux) =
            Quot.mk _ (swapCaps a b y)) := by
      intro x y hxy
      induction hxy with
      | rel x y h =>
        exact ⟨h.counts_eq.2.2, fun ha hb => class_eq_of_wRel ((rel_swapCaps ha hb).2.1 h)⟩
      | refl x => exact ⟨rfl, fun _ _ => rfl⟩
      | symm x y _ ih =>
        exact ⟨ih.1.symm, fun ha hb => (ih.2 (ih.1 ▸ ha) (ih.1 ▸ hb)).symm⟩
      | trans x y z _ _ ih ih' =>
        exact ⟨ih'.1.trans ih.1,
          fun ha hb => (ih.2 ha hb).trans (ih'.2 (ih.1.symm ▸ ha) (ih.1.symm ▸ hb))⟩
    exact (key d d' h).2 ha hb
  · rw [← hr.2.2.2.1 ε]
    exact properOp_of_valid hv (valid_foamAux hv (Sum.inl _))
  · rw [← (unzips_swapCaps hd ha hb ε).2.2]
    exact properOp_of_valid hv (valid_foamAux hv (Sum.inr (Sum.inl _)))
  · rw [← hr.2.2.2.2.1 ε]
    exact properOp_of_valid hv (valid_foamAux hv (Sum.inr (Sum.inr _)))
  · rw [← hr.2.2.2.2.2.2.1 ins out D]
    exact properOp_of_valid hv (hv.rewire D)
  · rw [← hr.2.2.2.2.2.2.2.1 e]
    exact properJuxt_of_valid hv he

/-- The unzips and the numbers of the vertices, on classes: with the numbers of two consecutive
vertices exchanged, the unzip at the renamed end gives the class of the unzip, or, when both
vertices remain, the class of the unzip with two consecutive numbers exchanged. -/
theorem class_unzip_renumbered {d : Diagram Bool} (hd : d.Valid) {k : ℕ}
    (hk : k + 1 < d.vertices.length) (ε : End) :
    FoamClass.aux (Sum.inr (Sum.inl (swapSuccEnd k ε)))
        (Quot.mk _ (swapVertices k (k + 1) d) : FoamClass WRel foamAux) =
      Quot.mk _ (unzipAt ε d) ∨
    ∃ j, j + 1 < (unzipAt ε d).vertices.length ∧
      FoamClass.aux (Sum.inr (Sum.inl (swapSuccEnd k ε)))
          (Quot.mk _ (swapVertices k (k + 1) d) : FoamClass WRel foamAux) =
        Quot.mk _ (swapVertices j (j + 1) (unzipAt ε d)) := by
  have hv : (swapVertices k (k + 1) d).Valid :=
    Diagram.Valid.renumber (g := Equiv.swap k (k + 1)) (h := id) hd
      (Equiv.swap_apply_self k (k + 1)) (fun _ hl => swap_lt (by omega) hk hl) (fun _ => rfl)
      (fun _ hl => hl)
  have e : FoamClass.aux (Sum.inr (Sum.inl (swapSuccEnd k ε)))
      (Quot.mk _ (swapVertices k (k + 1) d) : FoamClass WRel foamAux) =
      Quot.mk _ (unzipAt (swapSuccEnd k ε) (swapVertices k (k + 1) d)) :=
    congrArg (Quot.mk _) (properOp_of_valid hv (valid_foamAux hv (Sum.inr (Sum.inl _))))
  rw [e]
  rcases (unzips_swapSucc hd hk ε).2.2 with h | ⟨j, hj, h⟩
  · exact Or.inl (congrArg (Quot.mk _) h)
  · exact Or.inr ⟨j, hj, congrArg (Quot.mk _) h⟩

/-- No relation renames an end: two diagrams related by a relation of w-tangled foams have the
same numbers of tangle ends, vertices and caps, and their edges run between the same pairs of
ends. An end therefore names the same edge of the skeleton in both diagrams, which is how the
operations name an edge. A relation of orientable w-tangled foams keeps moreover the list of
the types of the vertices: the only numbers that these relations exchange are those of
crossings. -/
theorem wRel_ends {d d' : Diagram Bool} :
    (WRel d d' → d'.ends = d.ends ∧ d'.vertices.length = d.vertices.length ∧ d'.caps = d.caps ∧
      (d'.strands.map fun s => (s.1, s.2.2)).Perm (d.strands.map fun s => (s.1, s.2.2))) ∧
    (ORel d d' → d'.vertices = d.vertices) :=
  ⟨fun h => ⟨h.counts_eq.1, h.counts_eq.2.1, h.counts_eq.2.2, h.ends_perm⟩,
    fun h => h.vertices_eq⟩

/-- The wiring diagram that crosses the two incoming ends of a vertex virtually. -/
def swapLegs : WiringDiagram [[false, false, true]] [false, false, true] :=
  WiringDiagram.ofList [4, 3, 5, 1, 0, 2] 0 (by decide)

/-- The wiring diagram that crosses the strands of a crossing virtually, on both sides. -/
def swapStrands : WiringDiagram [[false, false, true, true]] [false, false, true, true] :=
  WiringDiagram.ofList [5, 4, 7, 6, 1, 0, 3, 2] 0 (by decide)

/-- Virtual crossings are wirings: composed with one, the generating vertex becomes the vertex
with the opposite fly-in direction, whose inner edge comes from the first end, and a crossing
becomes the crossing in which the strand from the second end passes over. No move relates these
diagrams to the generators. -/
theorem act_virtual :
    ((genRep (drawn true)).act₁ swapLegs).1 =
      Diagram.mk 3 [true] 0 [(End.tangle 1, [], End.leg 0 2), (End.tangle 0, [], End.leg 0 1),
        (End.leg 0 0, [], End.tangle 2)] [] [] ∧
    ((crossingRep true).act₁ swapStrands).1 =
      Diagram.mk 4 [] 0 [(End.tangle 1, [Mark.over 0], End.tangle 3),
        (End.tangle 0, [Mark.under 0], End.tangle 2)] [] [true] ∧
    ¬ WRel ((genRep (drawn true)).act₁ swapLegs).1 (vertex true) ∧
    ¬ WRel ((crossingRep true).act₁ swapStrands).1 (crossing true) := by
  decide

/-- The relations are applied inside a disjoint union, under a wiring diagram and under an
auxiliary operation: two strands that cross twice with opposite signs, next to a crossing, are
congruent to two parallel strands next to the crossing, and so are their images under the
wiring diagram that crosses the first two strands virtually, and under the reversal of the
first strand. -/
theorem cong_in_context :
    Cong WRel foamAux (juxt (twice true false) (crossing true))
      (juxt twoStrands (crossing true)) ∧
    Cong WRel foamAux (rewire swapStrands (twice true false)) (rewire swapStrands twoStrands) ∧
    Cong WRel foamAux (switchEdge (End.tangle 0) (twice true false))
      (switchEdge (End.tangle 0) twoStrands) :=
  ⟨Cong.juxt_of_valid (by decide) (by decide) (by decide) (by decide)
      (Cong.of _ _ (by decide)) (Cong.refl _ _ _),
    Cong.rewire_of_valid swapStrands (by decide) (by decide) (by decide) (by decide)
      (Cong.of _ _ (by decide)),
    Cong.aux_of_valid (Sum.inl (End.tangle 0)) (by decide) (by decide)
      (valid_foamAux (by decide) _) (valid_foamAux (by decide) _) (Cong.of _ _ (by decide))⟩

/-- The wiring diagram that composes two tangles on one strand. -/
def composeOne : WiringDiagram [[false, true], [false, true]] [false, true] :=
  WiringDiagram.ofList [2, 5, 0, 4, 3, 1] 0 (by decide)

/-- In `wTF` the wen composed with itself is the class of a bare strand, and so is its kind
among the skeleta: two wens cancel. -/
theorem wen_wen :
    (wTF.op (Sum.inl (⟨_, _, composeOne⟩, [(wTF.gen (Sum.inr ())).1, (wTF.gen (Sum.inr ())).1]))
      (pair (wTF.gen (Sum.inr ())).2 (wTF.gen (Sum.inr ())).2)).1 = Quot.mk _ strand ∧
    (skeletonSig.cod (Sum.inl (⟨_, _, composeOne⟩,
      [(wTF.gen (Sum.inr ())).1, (wTF.gen (Sum.inr ())).1]))).1 = Quot.mk _ strand :=
  ⟨class_eq_of_wRel (by decide), Quot.sound (Cong.of _ _ (Or.inl (by decide)))⟩

/-- The object of `wTFo` given by a generator is the class of its diagram; the wen is not
among the generators. -/
theorem oGen_fst_snd (g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) :
    (wTFo.gen g).2.1 = Quot.mk _ (foamGen (Sum.inl g)) ∧
      (wTFo.gen g).1.1 = Quot.mk _ (foamGen (Sum.inl g)) :=
  ⟨rfl, rfl⟩

/-- The generators of `wTFo` are generators of `wTF`: each is the class of the same diagram
in both. -/
theorem oGen_gen (g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) :
    (wTFo.gen g).2.1 = Quot.mk _ (foamGen (Sum.inl g)) ∧
    (wTF.gen (Sum.inl g)).2.1 = Quot.mk _ (foamGen (Sum.inl g)) :=
  ⟨rfl, rfl⟩

/-- Diagrams that are congruent as orientable w-tangled foams, under the relations without
wens and the orientation switches, unzips, deletions and wenjugation, are congruent in `wTF`,
where wenjugation is not an operation: the reversal of all signs and vertex types carries
congruent diagrams of `wTF` to congruent diagrams. -/
theorem cong_wRel_of_oRel {d d' : Diagram Bool} :
    (Cong ORel ofoamAux d d' → Cong WRel foamAux d d') ∧
    (Cong WRel foamAux d d' → Cong WRel foamAux (wenjugate d) (wenjugate d')) :=
  ⟨Cong.of_orientable, Cong.wenjugate⟩

/-- Every object of `wTFo` is the class of a diagram generated by the crossings, the vertices
and the cap, whose skeleton is the kind of the object, and every such diagram gives an
object; none of these generators has a wen. -/
theorem oObj_generated :
    (∀ {β : oSkeletonSig.Kind} (x : wTFo.Obj β), ∃ d,
      Generated (fun g => foamGen (Sum.inl g)) ofoamAux d ∧ x.1 = Quot.mk _ d ∧
        β.1 = Quot.mk _ d) ∧
    (∀ d, Generated (fun g => foamGen (Sum.inl g)) ofoamAux d →
      ∃ (β : oSkeletonSig.Kind) (x : wTFo.Obj β), x.1 = Quot.mk _ d ∧ β.1 = Quot.mk _ d) ∧
    ∀ g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit, Mark.wen ∉ (foamGen (Sum.inl g)).marks := by
  refine ⟨fun {β} x => ?_, fun d h => ?_, by decide⟩
  · obtain ⟨d, hd, h⟩ := x.2.1
    exact ⟨d, hd, h.symm, by rw [← x.2.2, ← h]; rfl⟩
  · exact ⟨⟨Quot.mk _ d, Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩, ⟨Quot.mk _ d, ⟨d, h, rfl⟩, rfl⟩, rfl,
      rfl⟩

/-- One object of `wTFo` as the input of an operation with one input. -/
def oSingle {β : oSkeletonSig.Kind} (x : wTFo.Obj β) :
    ∀ i : Fin [β].length, wTFo.Obj ([β].get i)
  | ⟨0, _⟩ => x

/-- Wenjugation, as an operation of `wTFo`, sends the positive crossing to the negative
crossing. -/
theorem wenjugation_crossing :
    (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inl true)).1))
      (oSingle (wTFo.gen (Sum.inl true)).2)).1 = (wTFo.gen (Sum.inl false)).2.1 :=
  rfl

/-- Wenjugation has one input, and the kind of its output is the wenjugate of the kind: on
the skeleton of a valid diagram `d`, the skeleton of the wenjugate of `d`. -/
theorem oSkeletonSig_wenjugation (β : oSkeletonSig.Kind) :
    oSkeletonSig.dom (Sum.inr (Sum.inr (), β)) = [β] ∧
    ∀ d : Diagram Bool, d.Valid → β.1 = Quot.mk _ d →
      (oSkeletonSig.cod (Sum.inr (Sum.inr (), β))).1 = Quot.mk _ (wenjugate d) := by
  refine ⟨rfl, fun d hd h => ?_⟩
  change Skeleton.aux (Sum.inr ()) β.1 = _
  rw [h]
  exact congrArg (Quot.mk _) (properOp_of_valid hd (valid_wenjugate hd))

/-- Wenjugation, as an operation of `wTFo`, is an involution: applied twice to an object it
gives the object back. -/
theorem wenjugation_wenjugation {β : oSkeletonSig.Kind} (x : wTFo.Obj β) :
    (wTFo.op (Sum.inr (Sum.inr (), _))
      (oSingle (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x)))).1 = x.1 := by
  obtain ⟨c, ⟨d, hd, rfl⟩, hc⟩ := x
  have hv : d.Valid := hd.valid (by decide)
  have h1 : properOp (ofoamAux (Sum.inr ())) d = wenjugate d :=
    properOp_of_valid hv (valid_wenjugate hv)
  have h2 : properOp (ofoamAux (Sum.inr ())) (wenjugate d) = wenjugate (wenjugate d) :=
    properOp_of_valid (valid_wenjugate hv) (valid_wenjugate (valid_wenjugate hv))
  refine congrArg (Quot.mk _) (?_ : properOp (ofoamAux (Sum.inr ()))
    (properOp (ofoamAux (Sum.inr ())) d) = d)
  rw [h1, h2, wenjugate_wenjugate]

/-- In `wTFo` the two crossings have the same kind: the skeleton of two parallel strands. -/
theorem oKind_crossing (s : Bool) :
    (wTFo.gen (Sum.inl s)).1.1 = Quot.mk _ twoStrands := by
  refine Quot.sound (Cong.of _ _ (Or.inr ⟨?_, ?_⟩))
  · cases s <;> decide
  · cases s <;> decide

/-- Two objects of `wTFo` as the inputs of an operation with two inputs. -/
def oPair {β₁ β₂ : oSkeletonSig.Kind} (x : wTFo.Obj β₁) (y : wTFo.Obj β₂) :
    ∀ i : Fin [β₁, β₂].length, wTFo.Obj ([β₁, β₂].get i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- In `wTFo` the positive crossing followed by the negative crossing is the class of two
parallel strands: the second Reidemeister move. -/
theorem oClass_r2 :
    (wTFo.op (Sum.inl (⟨_, _, compose⟩,
        [(wTFo.gen (Sum.inl true)).1, (wTFo.gen (Sum.inl false)).1]))
      (oPair (wTFo.gen (Sum.inl true)).2 (wTFo.gen (Sum.inl false)).2)).1 =
      Quot.mk _ twoStrands :=
  Quot.sound (Cong.of _ _ (by decide))

/-- Two strands with one crossing of sign `s`, the first strand passing over the second, with
the words `a` and `b`, which may contain wens, on the two strands. -/
def wenEnds (a b : List Mark) (s : Bool) : Diagram Bool :=
  Diagram.mk 4 [] 0 [(End.tangle 0, a, End.tangle 2), (End.tangle 1, b, End.tangle 3)] [] [s]

/-- Wenjugation is what a wen at every tangle end gives: in `wTF` the positive crossing with a
wen at each of its four ends is the negative crossing, its wenjugate; the wens move past the two
passages, which changes the sign, and cancel in pairs. -/
theorem class_wenEnds :
    (Quot.mk _ (wenEnds [Mark.wen, Mark.over 0, Mark.wen] [Mark.wen, Mark.under 0, Mark.wen]
      true) : FoamClass WRel foamAux) = Quot.mk _ (wenjugate (crossing true)) :=
  (class_eq_of_wRel (by decide : WRel _
    (wenEnds [Mark.over 0, Mark.wen, Mark.wen] [Mark.wen, Mark.under 0, Mark.wen] false))).trans
    ((class_eq_of_wRel (by decide : WRel _
      (wenEnds [Mark.over 0, Mark.wen, Mark.wen] [Mark.under 0, Mark.wen, Mark.wen] false))).trans
      (class_eq_of_wRel (by decide : WRel _ (crossing false))))

/-- A closed circle that passes over a strand in a crossing of sign `s`; `a` is the word of
the strand and `b` the word of the circle. -/
def circleOver (a b : List Mark) (s : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, a, End.tangle 1)] [b] [s]

/-- The wiring diagram that closes the first strand of a tangle on two strands. -/
def closeFirst : WiringDiagram [[false, false, true, true]] [false, true] :=
  WiringDiagram.ofList [3, 5, 4, 0, 2, 1] 0 (by decide)

/-- Wenjugation, as an operation of `wTFo`, changes the signs of all crossings, also of a
crossing whose over strand is a closed circle, which no wen at a tangle end reaches: the
crossing of sign `s` with its first strand closed goes to the same foam with the crossing of
the other sign. -/
theorem wenjugation_circle (s : Bool) :
    (wTFo.op (Sum.inr (Sum.inr (), _)) (oSingle (wTFo.op (Sum.inl (⟨_, _, closeFirst⟩,
      [(wTFo.gen (Sum.inl s)).1])) (oSingle (wTFo.gen (Sum.inl s)).2)))).1 =
      Quot.mk _ (circleOver [Mark.under 0] [Mark.over 0] (!s)) :=
  congrArg (Quot.mk _) (by cases s <;> decide :
    properOp (ofoamAux (Sum.inr ())) (properOp (rewire closeFirst)
      (properJuxt (crossing s) empty)) = circleOver [Mark.under 0] [Mark.over 0] (!s))

/-- At the level of diagrams, too, wenjugation commutes with closing a strand: the circle over
a strand that comes from a crossing is wenjugated to the circle that comes from the wenjugate
crossing. -/
theorem wenjugate_closeFirst (s : Bool) :
    rewire closeFirst (crossing s) = circleOver [Mark.under 0] [Mark.over 0] s ∧
      wenjugate (rewire closeFirst (crossing s)) = rewire closeFirst (wenjugate (crossing s)) := by
  cases s <;> decide

/-- Wenjugation on a closed component, read in `wTF`. A crossing in which a closed circle
passes over a strand changes its sign for free there: two wens are created on the circle by
W², one of them travels around the circle past the over passage, which changes the sign, and
they cancel. So the foam with a wen at each of its two tangle ends, where the wens cancel
past the under passage without a change of sign, is in `wTF` also the class of the wenjugate
diagram, in which the sign is changed. No single relation of orientable foams changes this
sign. -/
theorem class_circleOver (s : Bool) :
    (Quot.mk _ (circleOver [Mark.under 0] [Mark.over 0] s) : FoamClass WRel foamAux) =
      Quot.mk _ (circleOver [Mark.under 0] [Mark.over 0] (!s)) ∧
    (Quot.mk _ (circleOver [Mark.wen, Mark.under 0, Mark.wen] [Mark.over 0] s) :
      FoamClass WRel foamAux) =
      Quot.mk _ (wenjugate (circleOver [Mark.under 0] [Mark.over 0] s)) ∧
    ¬ ORel (circleOver [Mark.under 0] [Mark.over 0] s)
      (circleOver [Mark.under 0] [Mark.over 0] (!s)) := by
  have h1 : (Quot.mk _ (circleOver [Mark.under 0] [Mark.over 0] s) : FoamClass WRel foamAux) =
      Quot.mk _ (circleOver [Mark.under 0] [Mark.over 0] (!s)) :=
    (class_eq_of_wRel (by cases s <;> decide : WRel
        (circleOver [Mark.under 0] [Mark.wen, Mark.wen, Mark.over 0] s)
        (circleOver [Mark.under 0] [Mark.over 0] s))).symm.trans
      ((class_eq_of_wRel (by cases s <;> decide : WRel
        (circleOver [Mark.under 0] [Mark.wen, Mark.wen, Mark.over 0] s)
        (circleOver [Mark.under 0] [Mark.wen, Mark.over 0, Mark.wen] (!s)))).trans
      ((class_eq_of_wRel (by cases s <;> decide : WRel
        (circleOver [Mark.under 0] [Mark.wen, Mark.over 0, Mark.wen] (!s))
        (circleOver [Mark.under 0] [Mark.wen, Mark.wen, Mark.over 0] (!s)))).trans
      (class_eq_of_wRel (by cases s <;> decide : WRel
        (circleOver [Mark.under 0] [Mark.wen, Mark.wen, Mark.over 0] (!s))
        (circleOver [Mark.under 0] [Mark.over 0] (!s))))))
  refine ⟨h1, ?_, by cases s <;> decide⟩
  refine (class_eq_of_wRel (by cases s <;> decide : WRel
        (circleOver [Mark.wen, Mark.under 0, Mark.wen] [Mark.over 0] s)
        (circleOver [Mark.under 0, Mark.wen, Mark.wen] [Mark.over 0] s))).trans
      ((class_eq_of_wRel (by cases s <;> decide : WRel
        (circleOver [Mark.under 0, Mark.wen, Mark.wen] [Mark.over 0] s)
        (circleOver [Mark.under 0] [Mark.over 0] s))).trans (h1.trans ?_))
  exact congrArg (Quot.mk _) (by cases s <;> decide)

/-- A merging vertex whose stem carries the word `w` and ends in a cap, next to a strand with
the word `u`; `s` are the signs of the crossings. -/
def capStem (w u : List Mark) (s : List Bool) : Diagram Bool :=
  Diagram.mk 4 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, w, End.cap 0), (End.tangle 2, u, End.tangle 3)] [] s

/-- Two capped edges with the words `a` (to the cap `1`) and `b` (to the cap `0`), next to a
strand with the word `u`; `s` are the signs of the crossings. -/
def capPair (a b u : List Mark) (s : List Bool) : Diagram Bool :=
  Diagram.mk 4 [] 2 [(End.tangle 0, a, End.cap 1), (End.tangle 1, b, End.cap 0),
    (End.tangle 2, u, End.tangle 3)] [] s

/-- The disc unzip of a capped edge with a wen agrees with moving the wen off the edge first.
On the capped stem the wen passes the over passage, which changes the sign of the crossing, and
disappears at the cap. The disc unzip of the stem with the wen has a wen on each copy, and
the same moves on the two copies lead to the disc unzip of the stem without the wen. -/
theorem discUnzip_wen_moved :
    (Quot.mk _ (capStem [Mark.wen, Mark.over 0] [Mark.under 0] [true]) :
      FoamClass WRel foamAux) = Quot.mk _ (capStem [Mark.over 0] [Mark.under 0] [false]) ∧
    discUnzip (End.leg 0 0) (capStem [Mark.wen, Mark.over 0] [Mark.under 0] [true]) =
      capPair [Mark.wen, Mark.over 1] [Mark.wen, Mark.over 0] [Mark.under 1, Mark.under 0]
        [true, true] ∧
    discUnzip (End.leg 0 0) (capStem [Mark.over 0] [Mark.under 0] [false]) =
      capPair [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0] [false, false] ∧
    (Quot.mk _ (capPair [Mark.wen, Mark.over 1] [Mark.wen, Mark.over 0]
      [Mark.under 1, Mark.under 0] [true, true]) : FoamClass WRel foamAux) =
      Quot.mk _ (capPair [Mark.over 1] [Mark.over 0] [Mark.under 1, Mark.under 0]
        [false, false]) :=
  ⟨(class_eq_of_wRel (by decide : WRel _
      (capStem [Mark.over 0, Mark.wen] [Mark.under 0] [false]))).trans
      (class_eq_of_wRel (by decide)),
    by decide, by decide,
    (class_eq_of_wRel (by decide : WRel _ (capPair [Mark.over 1, Mark.wen]
      [Mark.wen, Mark.over 0] [Mark.under 1, Mark.under 0] [true, false]))).trans
      ((class_eq_of_wRel (by decide : WRel _ (capPair [Mark.over 1, Mark.wen]
        [Mark.over 0, Mark.wen] [Mark.under 1, Mark.under 0] [false, false]))).trans
      ((class_eq_of_wRel (by decide : WRel _ (capPair [Mark.over 1]
        [Mark.over 0, Mark.wen] [Mark.under 1, Mark.under 0] [false, false]))).trans
      (class_eq_of_wRel (by decide))))⟩

/-- The disc unzip of a capped edge that crosses itself, with a wen between the two passages. -/
theorem discUnzip_kink_wen :
    discUnzip (End.leg 0 0) (capStem [Mark.under 0, Mark.wen, Mark.over 0] [] [true]) =
      capPair [Mark.under 3, Mark.under 2, Mark.wen, Mark.over 3, Mark.over 1]
        [Mark.under 1, Mark.under 0, Mark.wen, Mark.over 2, Mark.over 0] []
        [true, true, true, true] := by
  decide

/-- It agrees with moving the wen off the edge first: the wen passes the over passage, which changes
the sign of the crossing, and disappears at the cap. -/
theorem discUnzip_kink_wen_moved :
    (Quot.mk _ (capStem [Mark.under 0, Mark.wen, Mark.over 0] [] [true]) :
      FoamClass WRel foamAux) = Quot.mk _ (capStem [Mark.under 0, Mark.over 0] [] [false]) ∧
    (Quot.mk _ (discUnzip (End.leg 0 0)
        (capStem [Mark.under 0, Mark.wen, Mark.over 0] [] [true])) : FoamClass WRel foamAux) =
      Quot.mk _ (discUnzip (End.leg 0 0) (capStem [Mark.under 0, Mark.over 0] [] [false])) := by
  refine ⟨(class_eq_of_wRel (by decide : WRel _
      (capStem [Mark.under 0, Mark.over 0, Mark.wen] [] [false]))).trans
      (class_eq_of_wRel (by decide)), ?_⟩
  have h1 : discUnzip (End.leg 0 0) (capStem [Mark.under 0, Mark.over 0] [] [false]) =
      capPair [Mark.under 3, Mark.under 2, Mark.over 1, Mark.over 3]
        [Mark.under 1, Mark.under 0, Mark.over 0, Mark.over 2] []
        [false, false, false, false] := by decide
  rw [discUnzip_kink_wen, h1]
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 3, Mark.wen, Mark.over 1]
    [Mark.under 1, Mark.under 0, Mark.wen, Mark.over 2, Mark.over 0] []
    [true, true, true, false]))).trans ?_
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 3, Mark.over 1, Mark.wen]
    [Mark.under 1, Mark.under 0, Mark.wen, Mark.over 2, Mark.over 0] []
    [true, false, true, false]))).trans ?_
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 3, Mark.over 1]
    [Mark.under 1, Mark.under 0, Mark.wen, Mark.over 2, Mark.over 0] []
    [true, false, true, false]))).trans ?_
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 1, Mark.over 3]
    [Mark.under 1, Mark.under 0, Mark.wen, Mark.over 2, Mark.over 0] []
    [true, false, true, false]))).trans ?_
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 1, Mark.over 3]
    [Mark.under 1, Mark.under 0, Mark.over 2, Mark.wen, Mark.over 0] []
    [true, false, false, false]))).trans ?_
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 1, Mark.over 3]
    [Mark.under 1, Mark.under 0, Mark.over 2, Mark.over 0, Mark.wen] []
    [false, false, false, false]))).trans ?_
  refine (class_eq_of_wRel (by decide : WRel _ (capPair
    [Mark.under 3, Mark.under 2, Mark.over 1, Mark.over 3]
    [Mark.under 1, Mark.under 0, Mark.over 2, Mark.over 0] []
    [false, false, false, false]))).trans ?_
  exact class_eq_of_wRel (by decide)

/-! ### The numbers of the two caps of a disc unzip -/

/-- The name of an auxiliary operation of orientable w-tangled foams after the numbers `a` and
`b` of two caps are exchanged: the operation at the renamed end, and wenjugation. -/
def swapCapsAux (a b : ℕ) : (End ⊕ End ⊕ End) ⊕ Unit → (End ⊕ End ⊕ End) ⊕ Unit :=
  Sum.map (Sum.map (End.map id id fun c => if c = a then b else if c = b then a else c)
    (Sum.map (End.map id id fun c => if c = a then b else if c = b then a else c)
      (End.map id id fun c => if c = a then b else if c = b then a else c))) id

/-- Exchanging the numbers of two caps is a symmetry of the presentation of the orientable
w-tangled foams, and of the w-tangled foams: the renumbered diagram of a valid diagram is
valid; a relation of either sort between two diagrams, and the forgetting of the crossings,
hold between the renumbered diagrams; every auxiliary operation (the orientation switch, the
unzip of either sort and the deletion of a long strand, each at the renamed end, and
wenjugation) and the action of every wiring diagram commute with the renumbering. -/
theorem swapCaps_symmetry {d : Diagram Bool} (hd : d.Valid) {a b : ℕ} (ha : a < d.caps)
    (hb : b < d.caps) :
    (swapCaps a b d).Valid ∧
    (∀ d', ORel d d' → ORel (swapCaps a b d) (swapCaps a b d')) ∧
    (∀ d', WRel d d' → WRel (swapCaps a b d) (swapCaps a b d')) ∧
    (∀ d', Forget d d' → Forget (swapCaps a b d) (swapCaps a b d')) ∧
    (∀ i, ofoamAux (swapCapsAux a b i) (swapCaps a b d) = swapCaps a b (ofoamAux i d)) ∧
    ∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      rewire D (swapCaps a b d) = swapCaps a b (rewire D d) := by
  refine ⟨((rel_swapCaps ha hb (d' := d.skeleton)).2.2.1 ⟨hd, rfl⟩).1,
    fun d' => (rel_swapCaps ha hb).1, fun d' => (rel_swapCaps ha hb).2.1,
    fun d' => (rel_swapCaps ha hb).2.2.1, ?_,
    fun ins out D => (rel_swapCaps ha hb (d' := d)).2.2.2.2.2.2.1 ins out D⟩
  rintro ((ε | ε | ε) | _)
  · exact (rel_swapCaps ha hb (d' := d)).2.2.2.1 ε
  · exact (unzips_swapCaps hd ha hb ε).2.2
  · exact (rel_swapCaps ha hb (d' := d)).2.2.2.2.1 ε
  · exact (rel_swapCaps ha hb (d' := d)).2.2.2.2.2.1

/-- The unzip of a capped edge with the other numbering of the two caps: as `discUnzipWith`,
but the copy that continues the inner edge runs to the new cap, numbered last, and the copy
that continues the outer edge keeps the cap `c`. -/
def discUnzipWithOther (v c : ℕ) (wi wo : List Mark) (d : Diagram Bool) : Diagram Bool :=
  match d.strandFrom (End.leg v 0) with
  | none => d
  | some s =>
    let d₁ : Diagram Bool := Diagram.mk d.ends d.vertices (d.caps + 1)
      ((End.leg v 1, wi, End.cap d.caps) :: (End.leg v 2, wo, End.cap c) :: d.strands.erase s)
      d.loops d.chords
    let d₂ := fuse (End.leg v 2) (fuse (End.leg v 1) d₁)
    (d₂.mapEnds (End.map id (shiftDown [v]) id)).setVertices (d.vertices.eraseIdx v)

/-- The disc unzip of the edge that starts at the stem of the vertex `v`, with the other
numbering of the two caps. -/
def discUnzipFromOther (v : ℕ) (d : Diagram Bool) : Diagram Bool :=
  match d.strandFrom (End.leg v 0) with
  | some (_, w, End.cap c) =>
    if DiscUnzippable v c d then
      compact (discUnzipWithOther v c (doubled v w d).2.1 (doubled v w d).2.2 (doubled v w d).1)
    else d
  | _ => d

/-- The disc unzip with the other numbering of the two caps: the copy that continues the outer
edge keeps the number of the cap, and the copy that continues the inner edge gets the new
number. -/
def discUnzipOther (ε : End) (d : Diagram Bool) : Diagram Bool :=
  match ε with
  | End.leg v l =>
    if l = 0 then
      match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
      | some _, _ => discUnzipFromOther v d
      | none, some (End.cap c, _, _) =>
        let d₁ := switchEdge (End.leg v 2) (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d))
        if DiscUnzippable v c d₁ then
          switchEdge (End.cap c) (switchEdge (End.cap d.caps) (discUnzipFromOther v d₁))
        else d
      | _, _ => d
    else d
  | _ => d

/-- The disc unzip with the two caps numbered the other way, on the foam `discFoam`, on the
same foam with the three edges at the vertex reversed: the diagrams that the disc unzip gives,
with the numbers of the caps of the two copies exchanged. -/
theorem discUnzipOther_values :
    discUnzipOther (End.leg 0 0) discFoam =
      Diagram.mk 4 [] 2 [(End.tangle 0, [Mark.over 1], End.cap 0),
        (End.tangle 1, [Mark.over 0], End.cap 1),
        (End.tangle 2, [Mark.under 1, Mark.under 0], End.tangle 3)] [] [false, false] ∧
    discUnzipOther (End.leg 0 0)
      (Diagram.mk 4 [true] 1 [(End.leg 0 2, [], End.tangle 0), (End.leg 0 1, [], End.tangle 1),
        (End.cap 0, [Mark.over 0], End.leg 0 0), (End.tangle 2, [Mark.under 0], End.tangle 3)] []
        [true]) =
      Diagram.mk 4 [] 2 [(End.cap 0, [Mark.over 1], End.tangle 0),
        (End.cap 1, [Mark.over 0], End.tangle 1),
        (End.tangle 2, [Mark.under 1, Mark.under 0], End.tangle 3)] [] [true, true] := by
  decide

/-- Likewise on the foam `discBeside`. Where the disc unzip does not apply the diagram is
returned. -/
theorem discUnzipOther_discBeside :
    discUnzipOther (End.leg 0 0) discBeside = Diagram.mk 3 [] 3 [(End.tangle 1, [], End.cap 1),
      (End.tangle 2, [], End.cap 2), (End.tangle 0, [], End.cap 0)] [] [] ∧
    discUnzipOther (End.leg 0 0) (stemFoam true false [] [] []) = stemFoam true false [] [] [] ∧
    discUnzipOther (End.leg 0 1) discFoam = discFoam := by
  decide

/-- The two numberings of the caps of an unzipped capped edge differ by the exchange of the
two numbers. -/
theorem discUnzipWithOther_eq {d : Diagram Bool} (hd : d.HasSkeleton) {v c : ℕ}
    {w : List Mark} (hs : d.strandFrom (End.leg v 0) = some (End.leg v 0, w, End.cap c))
    (wi wo : List Mark) :
    discUnzipWithOther v c wi wo d = swapCaps c d.caps (discUnzipWith v c wi wo d) := by
  have hf : Function.Injective (End.map id id (Equiv.swap c d.caps)) :=
    End.map_injective Function.injective_id Function.injective_id (Equiv.swap c d.caps).injective
  have hsm : (End.leg v 0, w, End.cap c) ∈ d.strands := List.mem_of_find?_eq_some hs
  have hfix : ∀ e : End, e ≠ End.cap c → e ≠ End.cap d.caps →
      End.map id id (Equiv.swap c d.caps) e = e := by
    rintro (i | ⟨u, l⟩ | k) h1 h2
    · rfl
    · rfl
    · exact congrArg End.cap (Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg End.cap h))
        (fun h => h2 (congrArg End.cap h)))
  have hne : ∀ t ∈ d.strands.erase (End.leg v 0, w, End.cap c),
      (End.map id id (Equiv.swap c d.caps) t.1, t.2.1, End.map id id (Equiv.swap c d.caps) t.2.2)
        = t := by
    intro t ht
    have m6 : End.cap c ∈ d.stops := List.mem_map.2 ⟨_, hsm, rfl⟩
    have h1 : t.1 ∈ d.starts := List.mem_map.2 ⟨t, List.mem_of_mem_erase ht, rfl⟩
    have h2 := ((mem_erase_ends hd hsm t.2.2).2).1 (List.mem_map.2 ⟨t, ht, rfl⟩)
    rw [hfix t.1 (fun h => hd.not_mem_stops h1 (h ▸ m6)) (fun h =>
        cap_caps_not_mem_skeletonEnds d (hd.mem_iff.1 (mem_strandEnds_of_mem_starts (h ▸ h1)))),
      hfix t.2.2 h2.2 (fun h =>
        cap_caps_not_mem_skeletonEnds d (hd.mem_iff.1 (mem_strandEnds_of_mem_stops (h ▸ h2.1))))]
  have e0 : renumberTypes id (d.vertices.eraseIdx v) = d.vertices.eraseIdx v := by
    refine List.ext_getElem (by simp [renumberTypes]) fun i h1 h2 => ?_
    simp [renumberTypes, List.getD_eq_getElem?_getD, h2]
  have e1 : Diagram.mk d.ends d.vertices (d.caps + 1)
      ((End.leg v 1, wi, End.cap d.caps) :: (End.leg v 2, wo, End.cap c) ::
        d.strands.erase (End.leg v 0, w, End.cap c)) d.loops d.chords =
      (Diagram.mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
        (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
        d.loops d.chords).renumber id (Equiv.swap c d.caps) := by
    rw [renumber_id_left]
    change _ = Diagram.mk d.ends d.vertices (d.caps + 1)
      (((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
        d.strands.erase (End.leg v 0, w, End.cap c)).map fun s =>
          (End.map id id (Equiv.swap c d.caps) s.1, s.2.1,
            End.map id id (Equiv.swap c d.caps) s.2.2)) d.loops d.chords
    rw [List.map_cons, List.map_cons, List.map_congr_left hne, List.map_id']
    change _ = Diagram.mk d.ends d.vertices (d.caps + 1)
      ((End.leg v 1, wi, End.cap (Equiv.swap c d.caps c)) ::
        (End.leg v 2, wo, End.cap (Equiv.swap c d.caps d.caps)) :: _) d.loops d.chords
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  have e2 := foldr_fuse_renumber hf [End.leg v 2, End.leg v 1]
    (Diagram.mk d.ends d.vertices (d.caps + 1) ((End.leg v 1, wi, End.cap c) ::
      (End.leg v 2, wo, End.cap d.caps) :: d.strands.erase (End.leg v 0, w, End.cap c))
      d.loops d.chords)
  rw [discUnzipWith_of hs]
  unfold discUnzipWithOther
  rw [hs]
  change ((List.foldr fuse (Diagram.mk d.ends d.vertices (d.caps + 1)
      ((End.leg v 1, wi, End.cap d.caps) :: (End.leg v 2, wo, End.cap c) ::
        d.strands.erase (End.leg v 0, w, End.cap c)) d.loops d.chords)
      ([End.leg v 2, End.leg v 1].map (End.map id id (Equiv.swap c d.caps)))).mapEnds
        (End.map id (shiftDown [v]) id)).setVertices (d.vertices.eraseIdx v) = _
  rw [e1, e2, ← e0]
  rw [mapEnds_renumber_eq (g := id) (h := Equiv.swap c d.caps) (g' := id)
    (r := shiftDown [v]) (r' := shiftDown [v]) (d.vertices.eraseIdx v) (fun s _ => ?_)]
  · rw [e0]
    exact (renumber_id_left _ _)
  · constructor
    · rcases s.1 with i | ⟨u, l⟩ | k <;> rfl
    · rcases s.2.2 with i | ⟨u, l⟩ | k <;> rfl

/-- The two numberings of the caps in the disc unzip of an edge that starts at the stem of a
vertex differ by the exchange of the two numbers. -/
theorem discUnzipFromOther_eq {d : Diagram Bool} (hd : d.HasSkeleton) {v c : ℕ}
    (hu : DiscUnzippable v c d) :
    discUnzipFromOther v d = swapCaps c d.caps (discUnzipFrom v d) := by
  obtain ⟨-, -, w, hs⟩ := id hu
  have hD : (doubled v w d).1.HasSkeleton := (hasSkeleton_doubled v w d).2 hd
  have hs₁ : (doubled v w d).1.strandFrom (End.leg v 0) =
      some (End.leg v 0, (doubled v w d).2.1, End.cap c) := by
    rw [strandFrom_doubled, hs]
    rfl
  rw [discUnzipFrom_of hs hu]
  unfold discUnzipFromOther
  rw [hs]
  change (if DiscUnzippable v c d then compact (discUnzipWithOther v c (doubled v w d).2.1
    (doubled v w d).2.2 (doubled v w d).1) else d) = _
  rw [if_pos hu, discUnzipWithOther_eq hD hs₁]
  exact compact_mapEnds (f := End.map id id fun k => if k = c then d.caps else
    if k = d.caps then c else k) _

/-- Where the edge that starts at the stem of a vertex cannot be unzipped as a capped edge, the
disc unzip with the other numbering returns the diagram. -/
theorem discUnzipFromOther_of_not {d : Diagram Bool} {v : ℕ} (h : ∀ c, ¬DiscUnzippable v c d) :
    discUnzipFromOther v d = d := by
  unfold discUnzipFromOther
  split
  · exact if_neg (h _)
  · rfl

/-- The two numberings of the caps of a disc unzip, in general. For a valid diagram `d` and an
end `ε`, either the disc unzip does not apply, and with either numbering the diagram is
returned; or the edge at the stem `ε` runs to or from a cap `c`, the disc unzip has one cap
more than `d`, so that `c` and `d.caps` are the numbers of the caps of the two copies, and the
disc unzip with the other numbering is the disc unzip with these two numbers exchanged. -/
theorem discUnzipOther_eq {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    (discUnzip ε d = d ∧ discUnzipOther ε d = d) ∨
    ∃ c w, (d.strandFrom ε = some (ε, w, End.cap c) ∨ d.strandInto ε = some (End.cap c, w, ε)) ∧
      c < d.caps ∧ (discUnzip ε d).caps = d.caps + 1 ∧
      discUnzipOther ε d = swapCaps c d.caps (discUnzip ε d) := by
  have hcaps : ∀ {x : Diagram Bool} {v c : ℕ}, DiscUnzippable v c x →
      (discUnzipFrom v x).caps = x.caps + 1 := by
    intro x v c hu
    obtain ⟨-, -, w, hs⟩ := id hu
    have hs₁ : (doubled v w x).1.strandFrom (End.leg v 0) =
        some (End.leg v 0, (doubled v w x).2.1, End.cap c) := by
      rw [strandFrom_doubled, hs]
      rfl
    rw [discUnzipFrom_of hs hu]
    exact (counts_discUnzipWith hs₁ c _ _).2.2
  have hlt : ∀ {c : ℕ} {s : Strand}, s ∈ d.strands → (s.1 = End.cap c ∨ s.2.2 = End.cap c) →
      c < d.caps := by
    intro c s hs h
    refine lt_of_cap_mem_skeletonEnds (hd.1.mem_iff.1 ?_)
    rcases h with h | h
    · exact h ▸ mem_strandEnds_of_mem_starts (List.mem_map.2 ⟨s, hs, rfl⟩)
    · exact h ▸ mem_strandEnds_of_mem_stops (List.mem_map.2 ⟨s, hs, rfl⟩)
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    have hO : discUnzipOther (End.leg v 0) d =
        match d.strandFrom (End.leg v 0), d.strandInto (End.leg v 0) with
        | some _, _ => discUnzipFromOther v d
        | none, some (End.cap c, _, _) =>
          if DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
              (switchEdge (End.leg v 0) d))) then
            switchEdge (End.cap c) (switchEdge (End.cap d.caps) (discUnzipFromOther v
              (switchEdge (End.leg v 2) (switchEdge (End.leg v 1) (switchEdge (End.leg v 0) d)))))
          else d
        | _, _ => d := rfl
    rcases hfd : d.strandFrom (End.leg v 0) with _ | s
    · rcases hid : d.strandInto (End.leg v 0) with _ | ⟨x, w, e'⟩
      · exact Or.inl ⟨discUnzip_of_into_not_cap hfd (fun t ht => by rw [hid] at ht; cases ht),
          by rw [hO, hfd, hid]⟩
      · have he' : e' = End.leg v 0 := by
          simpa using List.find?_some hid
        subst he'
        rcases x with i | ⟨u, l⟩ | c
        · exact Or.inl ⟨discUnzip_of_into_not_cap hfd (fun t ht c hx => by
            rw [hid] at ht; cases ht; cases hx), by rw [hO, hfd, hid]⟩
        · exact Or.inl ⟨discUnzip_of_into_not_cap hfd (fun t ht c hx => by
            rw [hid] at ht; cases ht; cases hx), by rw [hO, hfd, hid]⟩
        · have hid' : d.strandInto (End.leg v 0) = some (End.cap c, w, End.leg v 0) := hid
          have hO' : discUnzipOther (End.leg v 0) d =
              if DiscUnzippable v c (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
                  (switchEdge (End.leg v 0) d))) then
                switchEdge (End.cap c) (switchEdge (End.cap d.caps) (discUnzipFromOther v
                  (switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
                    (switchEdge (End.leg v 0) d)))))
              else d := by
            rw [hO, hfd, hid']
          rw [hO', discUnzip_of_into_cap hfd hid']
          obtain ⟨d₁, hd₁⟩ : ∃ d₁, d₁ = switchEdge (End.leg v 2) (switchEdge (End.leg v 1)
            (switchEdge (End.leg v 0) d)) := ⟨_, rfl⟩
          have vd₁ : d₁.Valid := by
            rw [hd₁]
            exact (valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 ((valid_switchEdge _ _).2 hd))
          have hc₁ : d₁.caps = d.caps := by
            rw [hd₁, caps_switchEdge, caps_switchEdge, caps_switchEdge]
          rw [← hd₁]
          by_cases hc : DiscUnzippable v c d₁
          · refine Or.inr ⟨c, w, Or.inr rfl, hlt (List.mem_of_find?_eq_some hid') (Or.inl rfl),
              ?_, ?_⟩
            · rw [if_pos hc, caps_switchEdge, caps_switchEdge, hcaps hc, hc₁]
            · have hf : Function.Injective (End.map id id (Equiv.swap c d.caps)) :=
                End.map_injective Function.injective_id Function.injective_id
                  (Equiv.swap c d.caps).injective
              have e : ∀ x : Diagram Bool, swapCaps c d.caps x =
                  x.renumber id (Equiv.swap c d.caps) :=
                fun x => (renumber_id_left (Equiv.swap c d.caps) x).symm
              rw [if_pos hc, if_pos hc, discUnzipFromOther_eq vd₁.1 hc, hc₁, e, e,
                ← switchEdge_renumber hf, ← switchEdge_renumber hf]
              change switchEdge (End.cap c) (switchEdge (End.cap d.caps) _) =
                switchEdge (End.cap (Equiv.swap c d.caps d.caps))
                  (switchEdge (End.cap (Equiv.swap c d.caps c)) _)
              rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
          · exact Or.inl ⟨if_neg hc, if_neg hc⟩
    · have hO' : discUnzipOther (End.leg v 0) d = discUnzipFromOther v d := by
        rw [hO, hfd]
      rw [hO', discUnzip_of_from hfd]
      by_cases hu : ∃ c, DiscUnzippable v c d
      · obtain ⟨c, hu⟩ := hu
        obtain ⟨-, -, w, hs⟩ := id hu
        exact Or.inr ⟨c, w, Or.inl (hfd.symm.trans hs),
          hlt (List.mem_of_find?_eq_some hs) (Or.inr rfl), hcaps hu,
          discUnzipFromOther_eq hd.1 hu⟩
      · exact Or.inl ⟨discUnzipFrom_of_not fun c hc => hu ⟨c, hc⟩,
          discUnzipFromOther_of_not fun c hc => hu ⟨c, hc⟩⟩
  · refine Or.inl ⟨discUnzip_of_ne (fun v hv => hε ⟨v, hv⟩) d, ?_⟩
    rcases ε with i | ⟨v, l⟩ | c
    · rfl
    · change (if l = 0 then _ else d) = d
      rw [if_neg fun hl => hε ⟨v, by rw [hl]; rfl⟩]
    · rfl

/-- The choice between the two numberings of the caps of a disc unzip is harmless. For a valid
diagram `d` the disc unzip with the other numbering is valid, and either both numberings
return `d`, or the two results differ by the exchange of the numbers `c` and `d.caps` of the
caps of the two copies, and under this exchange the relations and the operations correspond:
a relation of orientable w-tangled foams, or of w-tangled foams, from the disc unzip to a
diagram `y` gives the relation from the disc unzip with the other numbering to `y` with the
two numbers exchanged, and every auxiliary operation, taken at the renamed end, and the action
of every wiring diagram give on the one the result on the other with the two numbers
exchanged. -/
theorem discUnzip_caps {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    (discUnzipOther ε d).Valid ∧
    ((discUnzip ε d = d ∧ discUnzipOther ε d = d) ∨ ∃ c < d.caps,
      discUnzipOther ε d = swapCaps c d.caps (discUnzip ε d) ∧
      (∀ y, ORel (discUnzip ε d) y → ORel (discUnzipOther ε d) (swapCaps c d.caps y)) ∧
      (∀ y, WRel (discUnzip ε d) y → WRel (discUnzipOther ε d) (swapCaps c d.caps y)) ∧
      (∀ i, ofoamAux (swapCapsAux c d.caps i) (discUnzipOther ε d) =
        swapCaps c d.caps (ofoamAux i (discUnzip ε d))) ∧
      ∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
        rewire D (discUnzipOther ε d) = swapCaps c d.caps (rewire D (discUnzip ε d))) := by
  rcases discUnzipOther_eq hd ε with ⟨h1, h2⟩ | ⟨c, w, -, hc, hcaps, h⟩
  · exact ⟨h2.symm ▸ hd, Or.inl ⟨h1, h2⟩⟩
  · obtain ⟨v, r1, r2, -, r4, r5⟩ := swapCaps_symmetry (valid_discUnzip hd ε)
      (a := c) (b := d.caps) (by omega) (by omega)
    rw [h]
    exact ⟨v, Or.inr ⟨c, hc, rfl, r1, r2, r4, r5⟩⟩

/-- The wiring diagram that closes the stem of a merging vertex by a cap. -/
def capVertex : WiringDiagram [[false, false, true], [false]] [false, false] :=
  WiringDiagram.ofList [2, 3, 0, 1, 5, 4] 0 (by decide)

/-- The wiring diagram that puts two capped strands side by side, the first at the tangle end
`0`. -/
def twoCaps : WiringDiagram [[false], [false]] [false, false] :=
  WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide)

/-- The wiring diagram `twoCaps` with its two inputs in the other order. -/
def twoCapsSwap : WiringDiagram [[false], [false]] [false, false] :=
  WiringDiagram.ofList [3, 2, 1, 0] 0 (by decide)

/-- The two numberings of the caps of a disc unzip are the two orders of two inputs of a wiring
diagram. The disc unzip of a merging vertex whose stem is closed by a cap is two capped
strands; as a diagram on the skeleton it is the result of the wiring diagram `twoCapsSwap` on
two caps, and with the other numbering it is the result of `twoCaps`, which is the same wiring
diagram with its two inputs in the other order. -/
theorem discUnzip_caps_inputs :
    (act capVertex [vertex true, cap] : Diagram Bool) =
      Diagram.mk 2 [true] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
        (End.leg 0 0, [], End.cap 0)] [] [] ∧
    ORel (discUnzip (End.leg 0 0) (act capVertex [vertex true, cap]))
      (act twoCapsSwap [cap, cap]) ∧
    discUnzipOther (End.leg 0 0) (act capVertex [vertex true, cap]) = act twoCaps [cap, cap] ∧
    act twoCaps [cap, cap] = (Diagram.mk 2 [] 2 [(End.tangle 0, [], End.cap 0),
      (End.tangle 1, [], End.cap 1)] [] [] : Diagram Bool) := by
  decide

/-! ### Orientable w-tangled foams as w-tangled foams -/

/-- The class in `wTF` of a class of diagrams of orientable w-tangled foams: the diagram is
kept. -/
def toFoam : FoamClass ORel ofoamAux → FoamClass WRel foamAux :=
  Quot.map id fun _ _ h => h.of_orientable

/-- The skeleton in `wTF` of a skeleton of orientable w-tangled foams: the diagram is kept. -/
def toSkeleton : Skeleton ORel ofoamAux → Skeleton WRel foamAux :=
  Quot.map id fun _ _ h => h.skeleton_of_orientable

/-- The reversal of all signs and vertex types on the classes of `wTF`: wenjugation, which is
not among the operations of `wTF`. -/
def wenjugateClass : FoamClass WRel foamAux → FoamClass WRel foamAux :=
  Quot.map wenjugate fun _ _ h => h.wenjugate

/-- The map `toFoam` commutes with the disjoint union, with the action of every wiring
diagram, with the orientation switches, unzips and deletions and with the passage to
skeleta, and it sends wenjugation to the reversal of all signs and vertex types. -/
theorem toFoam_op (x y : FoamClass ORel ofoamAux) :
    toFoam (x.juxt y) = (toFoam x).juxt (toFoam y) ∧
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      toFoam (x.rewire D) = (toFoam x).rewire D) ∧
    (∀ i, toFoam (x.aux (Sum.inl i)) = (toFoam x).aux i) ∧
    (toFoam x).skeleton = toSkeleton x.skeleton ∧
    ∀ d : Diagram Bool, d.Valid →
      toFoam (FoamClass.aux (Sum.inr ()) (Quot.mk _ d)) =
        wenjugateClass (toFoam (Quot.mk _ d)) := by
  induction x using Quot.ind
  induction y using Quot.ind
  refine ⟨rfl, fun _ _ _ => rfl, fun _ => rfl, rfl, fun d hd => ?_⟩
  exact congrArg (Quot.mk _) (properOp_of_valid hd (valid_wenjugate hd))

/-- The kind of `wTF` of a kind of `wTFo`: the skeleton of a diagram of an orientable
w-tangled foam is the skeleton of a diagram of a w-tangled foam. -/
def inclKind (β : oSkeletonSig.Kind) : skeletonSig.Kind :=
  ⟨toSkeleton β.1, by
    obtain ⟨x, ⟨d, hd, rfl⟩, hx⟩ := β.2
    obtain ⟨d', hd', hc⟩ := hd.exists_cong_of_orientable
    refine ⟨Quot.mk _ d', ⟨d', hd', rfl⟩, ?_⟩
    rw [← hx]
    exact Quot.sound (Cong.mono _ _ (fun _ _ => Or.inl) hc)⟩

/-- The object of `wTF` given by an object of `wTFo`: orientable w-tangled foams are
w-tangled foams. -/
def incl {β : oSkeletonSig.Kind} (x : wTFo.Obj β) : wTF.Obj (inclKind β) :=
  ⟨toFoam x.1, by
    obtain ⟨d, hd, h⟩ := x.2.1
    obtain ⟨d', hd', hc⟩ := hd.exists_cong_of_orientable
    exact ⟨d', hd', by rw [← h]; exact Quot.sound hc⟩, by
    rw [(toFoam_op x.1 x.1).2.2.2.1, x.2.2]
    rfl⟩

/-- The map from `wTFo` to `wTF` sends the generators to the generators: the crossings, the
vertices and the cap of `wTFo` to those of `wTF`, with their kinds. -/
theorem incl_gen (g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit) :
    (incl (wTFo.gen g).2).1 = (wTF.gen (Sum.inl g)).2.1 ∧
    (inclKind (wTFo.gen g).1).1 = (wTF.gen (Sum.inl g)).1.1 :=
  ⟨rfl, rfl⟩

/-- The orientation switches, unzips and deletions of `wTF` restrict to `wTFo`: the map from
`wTFo` to `wTF` commutes with them, on objects and on kinds. -/
theorem incl_aux (i : End ⊕ End ⊕ End) {β : oSkeletonSig.Kind} (x : wTFo.Obj β) :
    (incl (wTFo.op (Sum.inr (Sum.inl i, β)) (oSingle x))).1 =
      (wTF.op (Sum.inr (i, inclKind β)) (single (incl x))).1 ∧
    (inclKind (oSkeletonSig.cod (Sum.inr (Sum.inl i, β)))).1 =
      (skeletonSig.cod (Sum.inr (i, inclKind β))).1 := by
  obtain ⟨c, h1, h2⟩ := x
  obtain ⟨⟨s⟩, hs⟩ := β
  induction c using Quot.ind
  exact ⟨rfl, rfl⟩

/-- The map `toFoam` commutes with the disjoint union of a list of classes. -/
theorem toFoam_juxtAll (l : List (FoamClass ORel ofoamAux)) :
    toFoam (FoamClass.juxtAll l) = FoamClass.juxtAll (l.map toFoam) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change toFoam (a.juxt (FoamClass.juxtAll l)) =
      (toFoam a).juxt (FoamClass.juxtAll (l.map toFoam))
    rw [← ih, (toFoam_op a _).1]

/-- The map from `wTFo` to `wTF` commutes with the action of a wiring diagram on one object
and on two objects. -/
theorem incl_wiring {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out)
    {β₁ β₂ : oSkeletonSig.Kind} (x : wTFo.Obj β₁) (y : wTFo.Obj β₂) :
    (incl (wTFo.op (Sum.inl (⟨_, _, D⟩, [β₁])) (oSingle x))).1 =
      (wTF.op (Sum.inl (⟨_, _, D⟩, [inclKind β₁])) (single (incl x))).1 ∧
    (incl (wTFo.op (Sum.inl (⟨_, _, D⟩, [β₁, β₂])) (oPair x y))).1 =
      (wTF.op (Sum.inl (⟨_, _, D⟩, [inclKind β₁, inclKind β₂])) (pair (incl x) (incl y))).1 := by
  constructor
  · change toFoam (FoamClass.rewire D (FoamClass.juxtAll [x.1])) =
      FoamClass.rewire D (FoamClass.juxtAll [toFoam x.1])
    rw [(toFoam_op _ x.1).2.1, toFoam_juxtAll]
    rfl
  · change toFoam (FoamClass.rewire D (FoamClass.juxtAll [x.1, y.1])) =
      FoamClass.rewire D (FoamClass.juxtAll [toFoam x.1, toFoam y.1])
    rw [(toFoam_op _ x.1).2.1, toFoam_juxtAll]
    rfl

/-- The crossings, the vertices, the cap and the strand have a tangle end on every component;
a circle over a strand has a closed component. -/
theorem isAnchored_gen :
    (∀ g : Bool ⊕ (Bool × Bool × Bool × Bool) ⊕ Unit, (foamGen (Sum.inl g)).IsAnchored) ∧
    strand.IsAnchored ∧ ∀ s, ¬(circleOver [Mark.under 0] [Mark.over 0] s).IsAnchored := by
  have key : ∀ d : Diagram Bool, d.loops = [] → d.Valid →
      (∀ s ∈ d.strands, ∃ i, d.Conn (End.tangle i) s.1.root ∨ d.Conn (End.tangle i) s.2.2.root) →
      d.IsAnchored := fun d hl hd h => by
    refine ⟨hl, fun ε hε => ?_⟩
    obtain ⟨s, hs, hm⟩ := List.mem_flatMap.1 (hd.1.symm.subset hε)
    have st : d.Conn s.1.root s.2.2.root := ⟨_, Walk.fwd hs (Walk.nil _)⟩
    obtain ⟨i, hi⟩ := h s hs
    refine ⟨i, ?_⟩
    rcases List.mem_cons.1 hm with rfl | hm
    · exact hi.elim id fun hi => d.connSetoid.trans hi (d.connSetoid.symm st)
    · obtain rfl := List.mem_singleton.1 hm
      exact hi.elim (fun hi => d.connSetoid.trans hi st) id
  have direct : ∀ d : Diagram Bool, d.loops = [] → d.Valid →
      (∀ s ∈ d.strands, ∃ i ∈ List.range d.ends, s.1 = End.tangle i ∨ s.2.2 = End.tangle i) →
      d.IsAnchored := fun d hl hd h => key d hl hd fun s hs => by
    obtain ⟨i, -, hi | hi⟩ := h s hs
    · exact ⟨i, Or.inl ⟨false, by rw [hi]; exact Walk.nil _⟩⟩
    · exact ⟨i, Or.inr ⟨false, by rw [hi]; exact Walk.nil _⟩⟩
  refine ⟨fun g => direct _ ?_ ?_ ?_, direct _ rfl (by decide) (by decide),
    fun s h => List.cons_ne_nil _ _ h.1⟩ <;> revert g <;> decide

/-- **Proposition 4.22 for the circuit algebra of the relations.** Two objects of `wTFo` on a
skeleton in which every component has a tangle end, given by valid diagrams without wens, are
equal as soon as the circuit algebra congruence generated by all relations of `wTF` (R1ˢ, R2, R3,
R4, OC, CP, FR, W², CW, TV, under disjoint unions and wiring diagrams) identifies the diagrams,
though the diagrams in between may have wens; in particular when a sequence of these relations
joins them, as in the proof of the source. So the relations of `wTFo` give on orientable foams
all that the wen relations give. -/
theorem incl_injective_of_relations {β : oSkeletonSig.Kind} (x y : wTFo.Obj β)
    {a b : Diagram Bool} (hx : x.1 = Quot.mk _ a) (hy : y.1 = Quot.mk _ b) (ha : a.Valid)
    (hb : b.Valid) (haw : Mark.wen ∉ a.marks) (hbw : Mark.wen ∉ b.marks) (hanc : a.IsAnchored)
    (h : Cong WRel noAux a b ∨ Relation.EqvGen WRel a b) : x = y :=
  Subtype.ext (hx.trans ((Quot.sound (h.elim (Cong.of_circuit ha hb haw hbw hanc)
    (Cong.of_eqvGen_wRel ha hb haw hbw hanc))).trans hy.symm))

/-- Wenjugation of an object of `wTFo` is, in `wTF`, the reversal of all signs and vertex
types of the object. -/
theorem incl_wenjugation {β : oSkeletonSig.Kind} (x : wTFo.Obj β) :
    (incl (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x))).1 = wenjugateClass (incl x).1 := by
  obtain ⟨c, ⟨d, hd, rfl⟩, hc⟩ := x
  exact (toFoam_op (Quot.mk _ d) (Quot.mk _ d)).2.2.2.2 d (hd.valid (by decide))

/-- The wens that an edge gets next to one of its ends when a wen is put at every tangle end:
one wen at a tangle end, none at a leg of a vertex or at a cap. -/
def wenAt : End → List Mark
  | End.tangle _ => [Mark.wen]
  | _ => []

/-- The diagram with a wen at every tangle end: every edge gets a wen next to each of its ends
that is a tangle end. -/
def wenAtEnds (d : Diagram Bool) : Diagram Bool :=
  d.setStrands (d.strands.map fun s => (s.1, wenAt s.1 ++ s.2.1 ++ wenAt s.2.2, s.2.2))

/-- Definition 4.20 of the source for all diagrams: a wen at every tangle end gives the
wenjugate. The positive crossing gets a wen at each of its four ends, the cap one wen, and a
closed component none; and for every valid diagram without wens the diagram with a wen at
every tangle end is joined by a chain of relations of w-tangled foams, each taken in either
direction, to the diagram with all signs of crossings and all types of vertices reversed, so
that the two have the same class in `wTF`. -/
theorem wenAtEnds_wenjugate :
    wenAtEnds (crossing true) =
      wenEnds [Mark.wen, Mark.over 0, Mark.wen] [Mark.wen, Mark.under 0, Mark.wen] true ∧
    wenAtEnds (Diagram.mk 1 [] 1 [(End.tangle 0, [], End.cap 0)] [] []) =
      Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.wen], End.cap 0)] [] [] ∧
    wenAtEnds (circleOver [Mark.under 0] [Mark.over 0] true) =
      circleOver [Mark.wen, Mark.under 0, Mark.wen] [Mark.over 0] true ∧
    ∀ d : Diagram Bool, d.Valid → Mark.wen ∉ d.marks →
      Relation.EqvGen WRel (wenAtEnds d) (wenjugate d) ∧
      (Quot.mk _ (wenAtEnds d) : FoamClass WRel foamAux) = wenjugateClass (Quot.mk _ d) := by
  refine ⟨by decide, by decide, by decide, fun d hd hw => ?_⟩
  have h : wenAtEnds d = Diagram.twist (Diagram.potOf true [] []) d := by
    refine Diagram.ext_of rfl ?_ rfl ?_ rfl rfl
    · change d.vertices = Diagram.twistTypes (Diagram.potOf true [] []) d.vertices
      refine List.ext_getElem (by rw [Diagram.length_twistTypes]) fun i h1 h2 => ?_
      rw [Diagram.getElem_twistTypes _ _ h1, Diagram.potOf_leg]
      simp
    · refine List.map_congr_left fun s _ => ?_
      have hat : ∀ ε : End, wenAt ε = if Diagram.potOf true [] [] ε then [Mark.wen] else [] :=
        fun ε => by
          induction ε using End.cases' with
          | tangle i => rfl
          | leg v l => rfl
          | cap k => rfl
      rw [hat, hat]
  have hr := Diagram.eqvGen_twist_wenjugate hd hw
  rw [← h] at hr
  exact ⟨hr, Quot.sound (Cong.of_eqvGen hr)⟩

/-- Wenjugation of an object of `wTFo` given by a valid diagram without wens is, in `wTF`, the
class of the diagram with a wen at every tangle end. -/
theorem incl_wenjugation_wens {β : oSkeletonSig.Kind} (x : wTFo.Obj β) {d : Diagram Bool}
    (hx : x.1 = Quot.mk _ d) (hd : d.Valid) (hw : Mark.wen ∉ d.marks) :
    (incl (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x))).1 = Quot.mk _ (wenAtEnds d) := by
  rw [incl_wenjugation x, (wenAtEnds_wenjugate.2.2.2 d hd hw).2]
  change wenjugateClass (toFoam x.1) = _
  rw [hx]
  rfl

/-- Wenjugation, as an operation of `wTFo`, commutes with the operations: the wenjugate of
the value of a wiring diagram on one or two foams is its value on their wenjugates, and the
wenjugate of a switch, an unzip or a deletion is that operation on the wenjugate. So the
wenjugate of a closed component is that of the open strand from which it was closed. -/
theorem wenjugation_natural {β₁ β₂ : oSkeletonSig.Kind} (x : wTFo.Obj β₁) (y : wTFo.Obj β₂) :
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      (wTFo.op (Sum.inr (Sum.inr (), _))
          (oSingle (wTFo.op (Sum.inl (⟨_, _, D⟩, [β₁, β₂])) (oPair x y)))).1 =
        (wTFo.op (Sum.inl (⟨_, _, D⟩, [_, _]))
          (oPair (wTFo.op (Sum.inr (Sum.inr (), β₁)) (oSingle x))
            (wTFo.op (Sum.inr (Sum.inr (), β₂)) (oSingle y)))).1) ∧
    ∀ i : End ⊕ End ⊕ End,
      (wTFo.op (Sum.inr (Sum.inr (), _))
          (oSingle (wTFo.op (Sum.inr (Sum.inl i, β₁)) (oSingle x)))).1 =
        (wTFo.op (Sum.inr (Sum.inl i, _))
          (oSingle (wTFo.op (Sum.inr (Sum.inr (), β₁)) (oSingle x)))).1 := by
  refine ⟨fun ins out D => ?_, fun i => FoamClass.aux_wenjugate_aux i x.1⟩
  have he : FoamClass.aux (Sum.inr ()) (Quot.mk _ empty : FoamClass ORel ofoamAux) =
      Quot.mk _ empty := congrArg (Quot.mk _) (by decide)
  change FoamClass.aux (Sum.inr ())
      (FoamClass.rewire D (x.1.juxt (y.1.juxt (Quot.mk _ empty)))) =
    FoamClass.rewire D ((x.1.aux (Sum.inr ())).juxt
      ((y.1.aux (Sum.inr ())).juxt (Quot.mk _ empty)))
  refine (FoamClass.aux_wenjugate_rewire D _).trans (congrArg (FoamClass.rewire D) ?_)
  refine (FoamClass.aux_wenjugate_juxt x.1 _).trans (congrArg (FoamClass.juxt _) ?_)
  exact (FoamClass.aux_wenjugate_juxt y.1 _).trans (congrArg (FoamClass.juxt _) he)

/-- Definition 4.20 determines wenjugation. Each generator is a valid diagram without wens, and
in `wTF` its wenjugate is the generator with a wen at every tangle end; and a map of the foams of
`wTFo` that commutes with disjoint union, wiring diagrams, switches, unzips and deletions, and
that takes these values on the empty foam and the generators, is wenjugation on every foam,
foams with closed components included. In particular it changes the sign of a crossing whose
over strand is a closed component, as `wenjugation_circle` computes. -/
theorem wenjugation_unique :
    (∀ g, (Quot.mk _ (wenAtEnds (foamGen (Sum.inl g))) : FoamClass WRel foamAux) =
      toFoam (Quot.mk _ (wenjugate (foamGen (Sum.inl g))))) ∧
    ∀ Φ : FoamClass ORel ofoamAux → FoamClass ORel ofoamAux,
      (∀ x y, Φ (x.juxt y) = (Φ x).juxt (Φ y)) →
      (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out) x,
        Φ (x.rewire D) = (Φ x).rewire D) →
      (∀ i x, Φ (x.aux (Sum.inl i)) = (Φ x).aux (Sum.inl i)) →
      Φ (Quot.mk _ empty) = Quot.mk _ empty →
      (∀ g, Φ (Quot.mk _ (foamGen (Sum.inl g))) =
        Quot.mk _ (wenjugate (foamGen (Sum.inl g)))) →
      ∀ (β : oSkeletonSig.Kind) (x : wTFo.Obj β),
        Φ x.1 = (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x)).1 := by
  have hv : ∀ g, (foamGen (Sum.inl g)).Valid ∧ Mark.wen ∉ (foamGen (Sum.inl g)).marks := by
    decide
  exact ⟨fun g => (wenAtEnds_wenjugate.2.2.2 _ (hv g).1 (hv g).2).2,
    fun Φ hj hw hu he hg _ x => IsGenerated.map_eq_aux_wenjugate Φ hj hw hu he hg x.2.1⟩

/-! ### The number of tangle ends modulo two -/

/-- The action of a wiring diagram keeps the number of tangle ends modulo two: the wires pair
the boundary points of the wiring diagram, and gluing two tangle ends removes two ends. -/
theorem ends_rewire_mod_two {σ : Type} {ins : List (List Bool)} {out : List Bool}
    (D : WiringDiagram ins out) (d : Diagram σ) : (rewire D d).ends % 2 = d.ends % 2 := by
  have hcontract : ∀ (i j : ℕ) (d : Diagram σ), (contract i j d).ends % 2 = d.ends % 2 := by
    intro i j d
    unfold contract
    split_ifs with h
    · change (d.ends - 2) % 2 = d.ends % 2
      omega
    · rfl
  have hlast : ∀ (m : ℕ) (d : Diagram σ),
      (contractLast out.length m d).ends % 2 = d.ends % 2 := by
    intro m
    induction m with
    | zero => exact fun _ => rfl
    | succ m ih =>
      intro d
      change (contractLast out.length m (contract _ _ d)).ends % 2 = _
      rw [ih, hcontract]
  have hne : ∀ p, D.pair p ≠ p := by
    intro p h
    have h' := (D.isPairing p).2
    simp only [h] at h'
    cases hb : (wireStops ins out)[p] <;> simp [hb] at h'
  have heven : 2 ∣ (wireStops ins out).length := by
    let τ : Equiv.Perm (Fin (wireStops ins out).length) :=
      ⟨D.pair, D.pair, fun p => (D.isPairing p).1, fun p => (D.isPairing p).1⟩
    have h := Equiv.Perm.two_dvd_card_support (σ := τ) (Equiv.ext fun p => (D.isPairing p).1)
    rwa [Finset.eq_univ_of_forall fun p => Equiv.Perm.mem_support.2 (hne p), Finset.card_univ,
      Fintype.card_fin] at h
  unfold rewire
  split_ifs with h
  · rw [hlast]
    change ((wireStops ins out).length + d.ends) % 2 = _
    omega
  · rfl

/-- The auxiliary operations of `wTF` and of `wTFo` keep the number of tangle ends modulo
two: the deletion of a long strand removes two ends, the other operations none. -/
theorem ends_aux_mod_two (d : Diagram Bool) :
    (∀ i, (foamAux i d).ends % 2 = d.ends % 2) ∧ ∀ i, (ofoamAux i d).ends % 2 = d.ends % 2 := by
  have hsw : ∀ (ε : End) (d : Diagram Bool), (switchEdge ε d).ends = d.ends := by
    intro ε d
    unfold switchEdge Diagram.switch
    split <;> rfl
  have hsv : ∀ (d : Diagram Bool) (vs : List Bool), (d.setVertices vs).ends = d.ends :=
    fun _ _ => rfl
  have hme : ∀ (f : End → End) (d : Diagram Bool), (d.mapEnds f).ends = d.ends :=
    fun _ _ => rfl
  have hedge : ∀ (v : ℕ) (d : Diagram Bool), (edgeUnzipFrom v d).ends = d.ends := by
    intro v d
    unfold edgeUnzipFrom
    split
    · split_ifs
      · change (edgeUnzipWith _ _ _ _ _).ends = _
        unfold edgeUnzipWith
        split
        · rfl
        · dsimp only
          rw [hsv, hme, ends_fuse, ends_fuse, ends_fuse, ends_fuse]
          rfl
      · rfl
    · rfl
  have hdisc : ∀ (v : ℕ) (d : Diagram Bool), (discUnzipFrom v d).ends = d.ends := by
    intro v d
    unfold discUnzipFrom
    split
    · split_ifs
      · change (discUnzipWith _ _ _ _ _).ends = _
        unfold discUnzipWith
        split
        · rfl
        · dsimp only
          rw [hsv, hme, ends_fuse, ends_fuse]
          rfl
      · rfl
    · rfl
  have hunzip : ∀ ε, (unzip ε d).ends = d.ends := by
    intro ε
    unfold unzip
    split
    · split_ifs
      · split
        · exact hedge _ _
        · split_ifs
          · exact hedge _ _
          · rfl
        · rfl
      · rfl
    · rfl
  have hdiscUnzip : ∀ ε, (discUnzip ε d).ends = d.ends := by
    intro ε
    unfold discUnzip
    split
    · split_ifs
      · split
        · exact hdisc _ _
        · dsimp only
          split_ifs
          · rw [hsw, hsw, hdisc, hsw, hsw, hsw]
          · rfl
        · rfl
      · rfl
    · rfl
  have hdelete : ∀ ε, (d.delete ε).ends % 2 = d.ends % 2 := by
    intro ε
    unfold Diagram.delete
    split
    · split_ifs with h
      · change (d.ends - 2) % 2 = d.ends % 2
        omega
      · rfl
    all_goals rfl
  have haux : ∀ i, (foamAux i d).ends % 2 = d.ends % 2 := by
    rintro (ε | ε | ε)
    · exact congrArg (· % 2) (hsw ε d)
    · change (unzipAt ε d).ends % 2 = _
      unfold unzipAt
      split_ifs
      · rw [hdiscUnzip]
      · rw [hunzip]
    · exact hdelete ε
  refine ⟨haux, ?_⟩
  rintro (i | _)
  · exact haux i
  · rfl

/-- The relations of w-tangled foams, those of orientable w-tangled foams and the forgetting
of the crossings keep the tangle ends. -/
theorem ends_eq_of_rel {d d' : Diagram Bool} :
    (ORel d d' → d'.ends = d.ends) ∧ (WRel d d' → d'.ends = d.ends) ∧
    (Forget d d' → d'.ends = d.ends) := by
  have ho : ORel d d' → d'.ends = d.ends := by
    rintro ⟨-, -, h | h | h | h | h | h | h | h⟩
    · exact h.1
    · obtain ⟨a, -, b, -, rfl⟩ := h
      rfl
    · obtain ⟨c, -, -, rfl⟩ := h
      rfl
    · obtain ⟨a, -, b, -, -, -, -, rfl⟩ := h
      rfl
    · obtain ⟨a, -, b, -, c, -, -, -, -, -, -, -, rfl⟩ := h
      rfl
    · obtain ⟨up, v, -, c, -, -, rfl⟩ := h
      rfl
    · obtain ⟨a, -, b, -, -, rfl⟩ := h
      rfl
    · obtain ⟨c, -, k, -, -, rfl⟩ := h
      rfl
  refine ⟨ho, ?_, ?_⟩
  · rintro (h | ⟨-, -, h | h | h | h⟩)
    · exact ho h
    · obtain ⟨c, -, rfl | ⟨-, rfl⟩⟩ := h <;> rfl
    · obtain rfl := h
      rfl
    · obtain ⟨k, -, -, rfl⟩ := h
      rfl
    · obtain ⟨v, -, -, -, -, rfl⟩ := h
      rfl
  · rintro ⟨-, rfl⟩
    rfl

/-- Forgetting the crossings keeps a diagram valid. -/
theorem valid_skeleton {σ τ : Type} {d : Diagram σ} (h : d.Valid) :
    (d.skeleton : Diagram τ).Valid :=
  h.skeleton

/-- Diagrams of the same class have the same number of tangle ends modulo two, when the
relations hold between valid diagrams and keep the tangle ends and the auxiliary operations
keep their number modulo two. -/
theorem ends_mod_two_of_mk_eq {σ κ : Type} {M : Diagram σ → Diagram σ → Prop}
    {u : κ → Diagram σ → Diagram σ} (hM : ∀ a b, M a b → a.Valid ∧ b.Valid ∧ b.ends = a.ends)
    (hu : ∀ i a, (u i a).ends % 2 = a.ends % 2) {d d' : Diagram σ}
    (h : (Quot.mk _ d : FoamClass M u) = Quot.mk _ d') : d.ends % 2 = d'.ends % 2 := by
  have hp : ∀ {a b : Diagram σ}, (a = b ∨ (a.Valid ∧ b.Valid ∧ a.ends % 2 = b.ends % 2)) →
      a.proper.ends % 2 = b.proper.ends % 2 := by
    rintro a b (rfl | ⟨ha, hb, hab⟩)
    · rfl
    · rw [proper_of_valid ha, proper_of_valid hb, hab]
  have hop : ∀ (f : Diagram σ → Diagram σ), (∀ a, (f a).ends % 2 = a.ends % 2) →
      ∀ a, (properOp f a).ends % 2 = a.proper.ends % 2 := by
    intro f hf a
    unfold properOp
    split_ifs
    · exact hf _
    · rfl
  have key : d = d' ∨ (d.Valid ∧ d'.Valid ∧ d.ends % 2 = d'.ends % 2) := by
    refine (Cong.equivalence M u).eqvGen_iff.1 (Quot.eqvGen_exact h)
      (fun a b => a = b ∨ (a.Valid ∧ b.Valid ∧ a.ends % 2 = b.ends % 2))
      ⟨fun _ => Or.inl rfl, ?_, ?_⟩ (fun a b hab => Or.inr ?_) ?_ ?_ ?_
    · rintro a b (rfl | ⟨ha, hb, hab⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb, ha, hab.symm⟩
    · rintro a b c (rfl | ⟨ha, hb, hab⟩) (rfl | ⟨hb', hc, hbc⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨hb', hc, hbc⟩
      · exact Or.inr ⟨ha, hb, hab⟩
      · exact Or.inr ⟨ha, hc, hab.trans hbc⟩
    · obtain ⟨ha, hb, hab⟩ := hM a b hab
      exact ⟨ha, hb, by rw [hab]⟩
    · intro a a' b b' h1 h2
      refine Or.inr ⟨valid_properJuxt a b, valid_properJuxt a' b', ?_⟩
      have e1 := hp h1
      have e2 := hp h2
      change (a.proper.ends + b.proper.ends) % 2 = (a'.proper.ends + b'.proper.ends) % 2
      omega
    · intro ins out D a b hab
      refine Or.inr ⟨valid_properOp _ a, valid_properOp _ b, ?_⟩
      rw [hop _ (ends_rewire_mod_two D), hop _ (ends_rewire_mod_two D), hp hab]
    · intro i a b hab
      refine Or.inr ⟨valid_properOp _ a, valid_properOp _ b, ?_⟩
      rw [hop _ (hu i), hop _ (hu i), hp hab]
  rcases key with rfl | ⟨-, -, h⟩
  · rfl
  · exact h

/-- Diagrams that give the same object of `wTF`, or the same skeleton, have the same number
of tangle ends modulo two. -/
theorem ends_mod_two_eq {d d' : Diagram Bool} :
    ((Quot.mk _ d : FoamClass WRel foamAux) = Quot.mk _ d' → d.ends % 2 = d'.ends % 2) ∧
    ((Quot.mk _ d : Skeleton WRel foamAux) = Quot.mk _ d' → d.ends % 2 = d'.ends % 2) :=
  ⟨ends_mod_two_of_mk_eq (fun _ _ h => ⟨(WRel.valid h).1, (WRel.valid h).2,
      ends_eq_of_rel.2.1 h⟩) fun i a => (ends_aux_mod_two a).1 i,
    ends_mod_two_of_mk_eq (fun _ _ h => h.elim
      (fun h => ⟨(WRel.valid h).1, (WRel.valid h).2, ends_eq_of_rel.2.1 h⟩)
      (fun h => ⟨h.1, h.2 ▸ valid_skeleton h.1, ends_eq_of_rel.2.2 h⟩))
      fun i a => (ends_aux_mod_two a).1 i⟩

/-- In `wTF` a vertex among the generators, of either type and with any directions of its
edges, is not equal to a crossing, and they are of different kinds; the cap is not equal to a
bare strand. -/
theorem vertex_ne_crossing (v : Bool × Bool × Bool × Bool) (s : Bool) :
    (wTF.gen (Sum.inl (Sum.inr (Sum.inl v)))).2.1 ≠ (wTF.gen (Sum.inl (Sum.inl s))).2.1 ∧
    (wTF.gen (Sum.inl (Sum.inr (Sum.inl v)))).1 ≠ (wTF.gen (Sum.inl (Sum.inl s))).1 ∧
    (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).2.1 ≠ Quot.mk _ strand := by
  obtain ⟨t, a, b, c⟩ := v
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := ends_mod_two_eq.1 h
    revert this
    cases t <;> cases a <;> cases b <;> cases c <;> cases s <;> decide
  · have := ends_mod_two_eq.2 (congrArg Subtype.val h)
    revert this
    cases t <;> cases a <;> cases b <;> cases c <;> cases s <;> decide
  · have := ends_mod_two_eq.1 h
    revert this
    decide

/-- In `wTFo` a vertex among the generators, of either type and with any directions of its
edges, is not equal to a crossing, and they are of different kinds. -/
theorem oVertex_ne_crossing (v : Bool × Bool × Bool × Bool) (s : Bool) :
    (wTFo.gen (Sum.inr (Sum.inl v))).2.1 ≠ (wTFo.gen (Sum.inl s)).2.1 ∧
    (wTFo.gen (Sum.inr (Sum.inl v))).1 ≠ (wTFo.gen (Sum.inl s)).1 := by
  obtain ⟨t, a, b, c⟩ := v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := ends_mod_two_of_mk_eq (fun _ _ h => ⟨h.1, h.2.1, ends_eq_of_rel.1 h⟩)
      (fun i a => (ends_aux_mod_two a).2 i) h
    revert this
    cases t <;> cases a <;> cases b <;> cases c <;> cases s <;> decide
  · have := ends_mod_two_of_mk_eq (fun _ _ h => h.elim
      (fun h => ⟨h.1, h.2.1, ends_eq_of_rel.1 h⟩)
      (fun h => ⟨h.1, h.2 ▸ valid_skeleton h.1, ends_eq_of_rel.2.2 h⟩))
      (fun i a => (ends_aux_mod_two a).2 i) (congrArg Subtype.val h)
    revert this
    cases t <;> cases a <;> cases b <;> cases c <;> cases s <;> decide

/-- The objects of `wTFo` given by the two vertices with the directions in which they are
drawn are the classes of the diagrams `vertex t`. -/
theorem oGen_vertex (t : Bool) :
    (wTFo.gen (Sum.inr (Sum.inl (t, t, !t, !t)))).2.1 = Quot.mk _ (vertex t) :=
  rfl

/-- Wenjugation, as an operation of `wTFo`, sends the vertex at which two edges merge into
the stem to the vertex of the other type with the same directions of its three edges. -/
theorem wenjugation_vertex :
    (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).1))
      (oSingle (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2)).1 =
      Quot.mk _ (wenVertex false 0 0 0) :=
  rfl

/-- The cap among the generators of `wTFo` is the class of one strand that runs into a cap;
wenjugation fixes it, the orientation switch sends it to the strand that leaves a cap, and it
is not the class of a bare strand. -/
theorem oGen_cap :
    (wTFo.gen (Sum.inr (Sum.inr ()))).2.1 =
      Quot.mk _ (Diagram.mk 1 [] 1 [(End.tangle 0, [], End.cap 0)] [] []) ∧
    (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inr ()))).1))
      (oSingle (wTFo.gen (Sum.inr (Sum.inr ()))).2)).1 = (wTFo.gen (Sum.inr (Sum.inr ()))).2.1 ∧
    (wTFo.op (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), (wTFo.gen (Sum.inr (Sum.inr ()))).1))
      (oSingle (wTFo.gen (Sum.inr (Sum.inr ()))).2)).1 =
      Quot.mk _ (Diagram.mk 1 [] 1 [(End.cap 0, [], End.tangle 0)] [] []) ∧
    (wTFo.gen (Sum.inr (Sum.inr ()))).2.1 ≠ Quot.mk _ strand := by
  refine ⟨rfl, rfl, rfl, fun h => ?_⟩
  have := ends_mod_two_of_mk_eq (fun _ _ h => ⟨h.1, h.2.1, ends_eq_of_rel.1 h⟩)
    (fun i a => (ends_aux_mod_two a).2 i) h
  revert this
  decide

/-! ### The wens and the congruence -/

/-- The edge of the strand with `k` wens, with its reduced wen parity. -/
theorem edgeParities_wens (k : ℕ) :
    (wens k).edgeParities = [(End.tangle 0, decide (k % 2 = 1), End.tangle 1)] := by
  have hc : wenCount (List.replicate k Mark.wen) = k := List.count_replicate_self
  change [(End.tangle 0, edgeParity (End.twist []) (End.tangle 0)
    (wenCount (List.replicate k Mark.wen)) (End.tangle 1), End.tangle 1)] = _
  rw [hc]
  change [(End.tangle 0, (true && (decide (k % 2 = 1) != (false != false))),
    End.tangle 1)] = _
  simp

/-- The congruence of w-tangled foams counts the wens on a strand modulo two: the strands with
`m` and with `n` wens give the same object of `wTF`, and likewise the same skeleton, exactly
when `m` and `n` have the same parity. Here the classes are those of the congruence that is
generated by the relations for the circuit algebra operations, the orientation switches, the
unzips and the deletions: no sequence of relations and operations removes the wen. -/
theorem class_wens_iff (m n : ℕ) :
    ((Quot.mk _ (wens m) : FoamClass WRel foamAux) = Quot.mk _ (wens n) ↔ m % 2 = n % 2) ∧
    ((Quot.mk _ (wens m) : Skeleton WRel foamAux) = Quot.mk _ (wens n) ↔ m % 2 = n % 2) := by
  have key : (wens n).edgeParities.Perm (wens m).edgeParities → m % 2 = n % 2 := by
    intro hp
    rw [edgeParities_wens, edgeParities_wens, List.perm_singleton] at hp
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, and_true, decide_eq_decide] at hp
    omega
  have hv : ∀ k, (wens k).Valid := by
    intro k
    have hm : (wens k).marks.filter (fun x => x ≠ Mark.wen) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      have hx' : x ∈ List.replicate k Mark.wen := by
        simpa [Diagram.marks, Diagram.words, wens] using hx
      simp [List.eq_of_mem_replicate hx']
    exact ⟨List.Perm.refl _, by rw [hm]; exact List.Perm.refl _⟩
  have red : ∀ k, Cong WRel foamAux (wens k) (wens (k % 2)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.lt_or_ge k 2 with hk | hk
      · rw [Nat.mod_eq_of_lt hk]
        exact Cong.refl _ _ _
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        rw [Nat.add_mod_right]
        exact Cong.trans _ _ (Cong.of _ _ (Or.inr ⟨hv _, hv _, Or.inr (Or.inl rfl)⟩))
          (ih j (by omega))
  have back : m % 2 = n % 2 → Cong WRel foamAux (wens m) (wens n) := by
    intro h
    have hn := red n
    rw [← h] at hn
    exact Cong.trans _ _ (red m) (Cong.symm _ _ hn)
  refine ⟨⟨fun h => key ?_, fun h => Quot.sound (back h)⟩,
    ⟨fun h => key ?_, fun h => Quot.sound (Cong.mono _ _ (fun _ _ hab => Or.inl hab) (back h))⟩⟩
  · exact Cong.edgeParities_perm ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h))
  · exact Cong.edgeParities_perm_of_forget
      ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h))

/-- The wen among the generators of `wTF` is not the bare strand: neither as an object nor as
a kind. -/
theorem gen_wen_ne_strand :
    (wTF.gen (Sum.inr ())).2.1 ≠ Quot.mk _ strand ∧
    (wTF.gen (Sum.inr ())).1.1 ≠ Quot.mk _ strand :=
  ⟨fun h => absurd ((class_wens_iff 1 0).1.1 h) (by decide),
    fun h => absurd ((class_wens_iff 1 0).2.1 h) (by decide)⟩

/-- The edges of a vertex with wens, with their reduced wen parities. -/
theorem edgeParities_wenVertex (t : Bool) (a b c : ℕ) :
    (wenVertex t a b c).edgeParities =
      [(End.tangle 0, (decide (a % 2 = 1) != !t), End.leg 0 2),
        (End.tangle 1, (decide (b % 2 = 1) != !t), End.leg 0 1),
        (End.leg 0 0, (decide (c % 2 = 1) != !t), End.tangle 2)] := by
  have hc : ∀ k, wenCount (List.replicate k Mark.wen) = k := fun k => List.count_replicate_self
  change [(End.tangle 0, edgeParity (End.twist [t]) (End.tangle 0)
      (wenCount (List.replicate a Mark.wen)) (End.leg 0 2), End.leg 0 2),
    (End.tangle 1, edgeParity (End.twist [t]) (End.tangle 1)
      (wenCount (List.replicate b Mark.wen)) (End.leg 0 1), End.leg 0 1),
    (End.leg 0 0, edgeParity (End.twist [t]) (End.leg 0 0)
      (wenCount (List.replicate c Mark.wen)) (End.tangle 2), End.tangle 2)] = _
  rw [hc, hc, hc]
  cases t <;> simp [edgeParity, End.twist, End.isCap]

/-- Two vertices with wens on their edges that give the same object of `wTF`, or the same
skeleton, have on each edge the same number of wens modulo two if they are of the same type,
and different numbers modulo two if they are of different types. In particular the two types
of vertices are different objects of different kinds, and the twisted vertex relation needs
its three wens, also up to the congruence. -/
theorem class_wenVertex {t t' : Bool} {a b c a' b' c' : ℕ}
    (h : (Quot.mk _ (wenVertex t a b c) : FoamClass WRel foamAux) =
        Quot.mk _ (wenVertex t' a' b' c') ∨
      (Quot.mk _ (wenVertex t a b c) : Skeleton WRel foamAux) =
        Quot.mk _ (wenVertex t' a' b' c')) :
    ((a % 2 = a' % 2) ↔ t = t') ∧ ((b % 2 = b' % 2) ↔ t = t') ∧ ((c % 2 = c' % 2) ↔ t = t') := by
  have hp : (wenVertex t' a' b' c').edgeParities.Perm (wenVertex t a b c).edgeParities := by
    rcases h with h | h
    · exact Cong.edgeParities_perm ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h))
    · exact Cong.edgeParities_perm_of_forget
        ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h))
  rw [edgeParities_wenVertex, edgeParities_wenVertex] at hp
  have h1 := hp.mem_iff (a := (End.tangle 0, (decide (a' % 2 = 1) != !t'), End.leg 0 2))
  have h2 := hp.mem_iff (a := (End.tangle 1, (decide (b' % 2 = 1) != !t'), End.leg 0 1))
  have h3 := hp.mem_iff (a := (End.leg 0 0, (decide (c' % 2 = 1) != !t'), End.tangle 2))
  revert h1 h2 h3
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one a' with ha' | ha' <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
    rcases Nat.mod_two_eq_zero_or_one b' with hb' | hb' <;>
    rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
    rcases Nat.mod_two_eq_zero_or_one c' with hc' | hc' <;>
    cases t <;> cases t' <;> simp [ha, ha', hb, hb', hc, hc'] <;> decide

/-- The two types of vertices are different objects of `wTF`, of different kinds; three wens
around a vertex of one type give the vertex of the other type, two wens do not. -/
theorem class_vertex_types :
    (Quot.mk _ (wenVertex true 0 0 0) : FoamClass WRel foamAux) ≠
      Quot.mk _ (wenVertex false 0 0 0) ∧
    (Quot.mk _ (wenVertex true 0 0 0) : Skeleton WRel foamAux) ≠
      Quot.mk _ (wenVertex false 0 0 0) ∧
    (Quot.mk _ (wenVertex true 1 1 1) : FoamClass WRel foamAux) =
      Quot.mk _ (wenVertex false 0 0 0) ∧
    (Quot.mk _ (wenVertex true 1 1 0) : FoamClass WRel foamAux) ≠
      Quot.mk _ (wenVertex false 0 0 0) :=
  ⟨fun h => absurd ((class_wenVertex (Or.inl h)).1.1 rfl) (by decide),
    fun h => absurd ((class_wenVertex (Or.inr h)).1.1 rfl) (by decide),
    class_eq_of_wRel wRel_tv.1,
    fun h => absurd ((class_wenVertex (Or.inl h)).2.2.1 rfl) (by decide)⟩

/-- The two types of vertices are different objects of `wTFo`, of different kinds, and
wenjugation, as an operation of `wTFo`, does not fix the generating vertex at which two edges
merge. -/
theorem oClass_vertex_types :
    (Quot.mk _ (wenVertex true 0 0 0) : FoamClass ORel ofoamAux) ≠
      Quot.mk _ (wenVertex false 0 0 0) ∧
    (Quot.mk _ (wenVertex true 0 0 0) : Skeleton ORel ofoamAux) ≠
      Quot.mk _ (wenVertex false 0 0 0) ∧
    (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).1))
      (oSingle (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2)).1 ≠
      (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2.1 := by
  have key : ¬ ParityEq (wenVertex true 0 0 0) (wenVertex false 0 0 0) := by
    intro h
    have hp := h.2.2.2
    rw [edgeParities_wenVertex, edgeParities_wenVertex] at hp
    revert hp
    decide
  refine ⟨fun h => key (Cong.parityEq_orientable (Or.inl ?_)),
    fun h => key (Cong.parityEq_orientable (Or.inr ?_)), fun h => key ?_⟩
  · exact (Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h)
  · exact (Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h)
  · rw [wenjugation_vertex] at h
    exact (Cong.parityEq_orientable
      (Or.inl ((Cong.equivalence _ _).eqvGen_iff.1 (Quot.eqvGen_exact h)))).symm

/-! ### The kinds are the circuit algebras of skeleta -/

/-- The kinds of `wTF` are the diagrams without crossings up to the relations W², CW and TV
alone: valid diagrams have one kind exactly when the diagrams left by forgetting their crossings
are joined by these three moves. -/
theorem skeleton_mk_eq_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) :
    (Quot.mk _ a : Skeleton WRel foamAux) = Quot.mk _ b ↔
      Relation.EqvGen (fun x y => x.Valid ∧ y.Valid ∧
        (Same x y ∨ MoveW2 x y ∨ MoveCW x y ∨ MoveTV x y)) a.skeleton b.skeleton :=
  Skeleton.mk_eq_iff ha hb

/-- The kinds of closed components: the closure of a wen, a bare circle and nothing have three
different kinds in `wTF`; a circle with two wens has the kind of the bare circle; and in `wTFo`
a bare circle is not the empty kind. -/
theorem kind_circles :
    (Quot.mk _ ((genRep (Sum.inr ())).act₁ closure).1 : Skeleton WRel foamAux) ≠
      Quot.mk _ (Diagram.mk 0 [] 0 [] [[]] []) ∧
    (Quot.mk _ ((genRep (Sum.inr ())).act₁ closure).1 : Skeleton WRel foamAux) ≠
      Quot.mk _ empty ∧
    (Quot.mk _ (Diagram.mk 0 [] 0 [] [[]] []) : Skeleton WRel foamAux) ≠ Quot.mk _ empty ∧
    (Quot.mk _ (Diagram.mk 0 [] 0 [] [[Mark.wen, Mark.wen]] []) : Skeleton WRel foamAux) =
      Quot.mk _ (Diagram.mk 0 [] 0 [] [[]] []) ∧
    (Quot.mk _ (Diagram.mk 0 [] 0 [] [[]] []) : Skeleton ORel ofoamAux) ≠ Quot.mk _ empty := by
  rw [rewire_closure.1]
  refine ⟨?_, ?_, ?_, Quot.sound (Cong.of _ _ (Or.inl (by decide))), ?_⟩
  · exact fun h => absurd (Skeleton.loopParities_perm_of_mk_eq h) (by decide)
  · exact fun h => absurd (Skeleton.loops_length_eq_of_mk_eq h) (by decide)
  · exact fun h => absurd (Skeleton.loops_length_eq_of_mk_eq h) (by decide)
  · exact fun h => absurd (Skeleton.loops_length_eq_of_mk_eq_orientable h) (by decide)

/-- The kinds of `wTFo` are the diagrams without crossings and without relations: valid diagrams
have one kind exactly when the diagrams left by forgetting their crossings agree up to the
listing of their edges and closed components. -/
theorem oSkeleton_mk_eq_iff {a b : Diagram Bool} (ha : a.Valid) (hb : b.Valid) :
    (Quot.mk _ a : Skeleton ORel ofoamAux) = Quot.mk _ b ↔
      Same (a.skeleton : Diagram Bool) b.skeleton := by
  refine ⟨Skeleton.same_skeleton_of_mk_eq_orientable ha hb, fun h => ?_⟩
  have hforget : ∀ {d : Diagram Bool}, d.Valid →
      (Quot.mk _ d : Skeleton ORel ofoamAux) = Quot.mk _ d.skeleton :=
    fun hd => Quot.sound (Cong.of _ _ (Or.inr ⟨hd, rfl⟩))
  rw [hforget ha, hforget hb]
  exact Quot.sound (Cong.of _ _ (Or.inl ⟨ha.skeleton, hb.skeleton, Or.inl h⟩))

/-- In `wTF` a foam of `wTFo` without tangle ends is its own wenjugate: Definition 4.20 puts no wen
on it. -/
theorem incl_wenjugation_closed {β : oSkeletonSig.Kind} (x : wTFo.Obj β) {d : Diagram Bool}
    (hx : x.1 = Quot.mk _ d) (hd : d.Valid) (hw : Mark.wen ∉ d.marks) (h0 : d.ends = 0) :
    (incl (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x))).1 = (incl x).1 := by
  have hat : ∀ ε ∈ d.strandEnds, wenAt ε = [] := fun ε hε => by
    induction ε using End.cases' with
    | tangle i =>
      exact absurd (h0 ▸ ArrowFlow.tangle_lt_of_mem (hd.1.subset hε)) (Nat.not_lt_zero i)
    | leg v l => rfl
    | cap k => rfl
  have h : wenAtEnds d = d := by
    refine Diagram.ext_of rfl rfl rfl ?_ rfl rfl
    conv_rhs => rw [← List.map_id d.strands]
    refine List.map_congr_left fun s hs => ?_
    rw [hat s.1 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_self⟩),
      hat s.2.2 (List.mem_flatMap.2 ⟨s, hs, List.mem_cons_of_mem _ List.mem_cons_self⟩)]
    simp
  rw [incl_wenjugation_wens x hx hd hw, h]
  exact (congrArg toFoam hx).symm

/-- A merging vertex and a splitting vertex joined along their three edges: a closed foam. -/
def closedFoam : Diagram Bool :=
  Diagram.mk 0 [true, false] 0 [(End.leg 0 0, [], End.leg 1 0), (End.leg 1 1, [], End.leg 0 1),
    (End.leg 1 2, [], End.leg 0 2)] [] []

/-- **Proposition 4.22, as we formalise it, fails in Lean for closed foams.** The closed foam of a merging and a splitting vertex
and its wenjugate are, in our formalisation, different objects of `wTFo`, of different kinds, and the same object of
`wTF`. -/
theorem incl_not_injective : ∃ (β : oSkeletonSig.Kind) (x : wTFo.Obj β),
    x.1 = Quot.mk _ closedFoam ∧ (oSkeletonSig.cod (Sum.inr (Sum.inr (), β))).1 ≠ β.1 ∧
    (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x)).1 ≠ x.1 ∧
    (incl (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x))).1 = (incl x).1 := by
  have hd : closedFoam.Valid := by decide
  have hw : Mark.wen ∉ closedFoam.marks := by decide
  have hg := isGenerated_classOf_wTFo hd hw
  let β : oSkeletonSig.Kind := ⟨Quot.mk _ closedFoam, _, hg, rfl⟩
  let x : wTFo.Obj β := ⟨Quot.mk _ closedFoam, hg, rfl⟩
  have key : (oSkeletonSig.cod (Sum.inr (Sum.inr (), β))).1 ≠ β.1 := by
    rw [(oSkeletonSig_wenjugation β).2 _ hd rfl]
    exact fun h => absurd ((oSkeleton_mk_eq_iff (valid_wenjugate hd) hd).1 h) (by decide)
  refine ⟨β, x, rfl, key, fun h => key ?_, incl_wenjugation_closed x rfl hd hw rfl⟩
  exact (wTFo.op (Sum.inr (Sum.inr (), β)) (oSingle x)).2.2.symm.trans
    ((congrArg FoamClass.skeleton h).trans x.2.2)

/-! ### Foams on one skeleton that differ -/

open FlowPairing SKTG.Parity in
/-- A crossing is not undone by any sequence of relations and operations: in `wTF` and in `wTFo`
the crossing of either sign differs from the two bare strands, although the two have one
skeleton. With the value one on both strands the pairing of flows modulo two is one on the
crossing and zero on the strands. -/
theorem class_crossing_ne_twoStrands (s : Bool) :
    (wTF.gen (Sum.inl (Sum.inl s))).2.1 ≠ Quot.mk _ twoStrands ∧
    (wTFo.gen (Sum.inl s)).2.1 ≠ Quot.mk _ twoStrands := by
  have hne : pairing (fun _ => 1) (fun e => if e.isCap then 0 else 1) (crossing s) ≠
      pairing (fun _ => 1) (fun e => if e.isCap then 0 else 1) twoStrands := by
    cases s <;> decide
  have hf : IsFlow (vertexSet (crossing s)) (crossing s) (fun _ => 1) :=
    ⟨fun _ _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  have hg : IsFlow (vertexSet (crossing s)) (crossing s)
      (fun e => if e.isCap then 0 else 1) :=
    ⟨by cases s <;> decide, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  exact ⟨fun h => hne (pairing_eq_of_mk_eq h hf hg fun _ => rfl),
    fun h => hne (pairing_eq_of_mk_eq_orientable h hf hg fun _ => rfl)⟩

open FlowPairing SKTG.Parity in
/-- A cap can be pulled out from under a strand but not from over it, up to the congruences of
`wTF` and `wTFo`: the capped strand crossing over is not the capped strand beside the other
strand, and the capped strand crossing under is. -/
theorem class_cap_pull :
    (Quot.mk _ (capCrossing false) : FoamClass WRel foamAux) ≠ Quot.mk _ capStrand ∧
    (Quot.mk _ (capCrossing false) : FoamClass ORel ofoamAux) ≠ Quot.mk _ capStrand ∧
    (Quot.mk _ (capCrossing true) : FoamClass WRel foamAux) = Quot.mk _ capStrand := by
  let g : End → ZMod 2 := fun e => if e = End.tangle 1 ∨ e = End.tangle 2 then 1 else 0
  have hne : pairing (fun _ => 1) g (capCrossing false) ≠
      pairing (fun _ => 1) g capStrand := by decide
  have hf : IsFlow (vertexSet (capCrossing false)) (capCrossing false) (fun _ => 1) :=
    ⟨fun _ _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  have hg : IsFlow (vertexSet (capCrossing false)) (capCrossing false) g :=
    ⟨by decide, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
  exact ⟨fun h => hne (pairing_eq_of_mk_eq h hf hg fun _ => rfl),
    fun h => hne (pairing_eq_of_mk_eq_orientable h hf hg fun _ => rfl),
    class_eq_of_wRel (Or.inl oRel_cp.1)⟩

/-- The global adjoint of the corrigendum is given by the operations that are kept: switching
both strands of a crossing and then wenjugating gives the crossing of the other sign with both
strands reversed, as does reversing all edges and putting a wen at every tangle end. -/
theorem adjoint_crossing (s : Bool) :
    wenjugate (switchEdge (End.tangle 1) (switchEdge (End.tangle 0) (crossing s))) =
      Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 3, [Mark.under 0], End.tangle 1)] [] [!s] := by
  cases s <;> decide

/-! ### A change of numbering is an isomorphism -/

open scoped Classical in
/-- The diagram in which the vertex `v` has the number `g v` and the cap `c` the number `h c`,
when `d` is valid and `g` and `h` keep the numbers that it does not use; else `d` itself. -/
noncomputable def renumberBy (g h : Equiv.Perm ℕ) (d : Diagram Bool) : Diagram Bool :=
  if d.Valid ∧ FixesFrom d.vertices.length g ∧ FixesFrom d.caps h then d.permute g h else d

/-- On a valid diagram whose unused numbers are kept, `renumberBy` is the permutation. -/
theorem renumberBy_of {g h : Equiv.Perm ℕ} {d : Diagram Bool} (hd : d.Valid)
    (hg : FixesFrom d.vertices.length g) (hh : FixesFrom d.caps h) :
    renumberBy g h d = d.permute g h :=
  if_pos ⟨hd, hg, hh⟩

/-- Renumbering keeps valid diagrams valid. -/
theorem valid_renumberBy (g h : Equiv.Perm ℕ) {d : Diagram Bool} (hd : d.Valid) :
    (renumberBy g h d).Valid := by
  unfold renumberBy
  split_ifs with e
  · exact hd.permute e.2.1 e.2.2
  · exact hd

/-- Renumbering back undoes a renumbering. -/
theorem renumberBy_symm (g h : Equiv.Perm ℕ) (d : Diagram Bool) :
    renumberBy g.symm h.symm (renumberBy g h d) = d := by
  by_cases e : d.Valid ∧ FixesFrom d.vertices.length g ∧ FixesFrom d.caps h
  · obtain ⟨hd, hg, hh⟩ := e
    rw [renumberBy_of hd hg hh, renumberBy_of (hd.permute hg hh)
      (by rw [length_vertices_permute]; exact hg.symm) hh.symm, permute_permute hg]
    have e1 : g.symm * g = 1 := Equiv.ext g.symm_apply_apply
    have e2 : h.symm * h = 1 := Equiv.ext h.symm_apply_apply
    rw [e1, e2, permute_one]
  · have h0 : renumberBy g h d = d := if_neg e
    rw [h0]
    exact if_neg fun ⟨hd, hg, hh⟩ => e ⟨hd, g.symm_symm ▸ hg.symm, h.symm_symm ▸ hh.symm⟩

/-- Renumbering respects the congruence without disc unzips, which is that of the foams. -/
theorem renumberBy_edgeCong {M : Diagram Bool → Diagram Bool → Prop} {o : Bool} (hM : IsMoves M)
    (g h : Equiv.Perm ℕ) {a b : Diagram Bool} (hab : EdgeCong M o a b) :
    EdgeCong M o (renumberBy g h a) (renumberBy g h b) := by
  rcases Cong.eq_or_valid (fun a b h => ⟨(hM.valid a b h).1, (hM.valid a b h).2.1⟩) hab with
    rfl | ⟨ha, hb⟩
  · exact Cong.refl _ _ _
  obtain ⟨-, hV, hK, -⟩ := (EdgeCong.steady hM ha hab).2.2.1
  by_cases e : FixesFrom a.vertices.length g ∧ FixesFrom a.caps h
  · rw [renumberBy_of ha e.1 e.2, renumberBy_of hb (hV ▸ e.1) (hK ▸ e.2)]
    exact EdgeCong.permute hM ha hab e.1 e.2
  · have h1 : renumberBy g h a = a := if_neg fun h' => e h'.2
    have h2 : renumberBy g h b = b :=
      if_neg fun h' => e ⟨hV.symm ▸ h'.2.1, hK.symm ▸ h'.2.2⟩
    rw [h1, h2]
    exact hab

/-- Renumbering on the classes of `wTF`. -/
noncomputable def renumberClass (g h : Equiv.Perm ℕ) :
    FoamClass WRel foamAux → FoamClass WRel foamAux :=
  Quot.map (renumberBy g h) fun _ _ hab => (cong_foamAux_iff isMoves_wRel splitSteps_wRel).2
    (renumberBy_edgeCong isMoves_wRel g h
      ((cong_foamAux_iff isMoves_wRel splitSteps_wRel).1 hab))

/-- Renumbering on the skeleta of `wTF`. -/
noncomputable def renumberSkel (g h : Equiv.Perm ℕ) :
    Skeleton WRel foamAux → Skeleton WRel foamAux :=
  Quot.map (renumberBy g h) fun _ _ hab =>
    (cong_foamAux_iff isMoves_wRel.forget splitSteps_wRel_forget).2
      (renumberBy_edgeCong isMoves_wRel.forget g h
        ((cong_foamAux_iff isMoves_wRel.forget splitSteps_wRel_forget).1 hab))

/-- Renumbering commutes with the passage to skeleta. -/
theorem skeleton_renumberClass (g h : Equiv.Perm ℕ) (x : FoamClass WRel foamAux) :
    (renumberClass g h x).skeleton = renumberSkel g h x.skeleton := by
  induction x using Quot.ind
  rfl

/-- The kind with the vertices and the caps renumbered. -/
noncomputable def renumberKind (g h : Equiv.Perm ℕ) (β : skeletonSig.Kind) : skeletonSig.Kind :=
  ⟨renumberSkel g h β.1, by
    obtain ⟨d, hd, hβ⟩ := kind_generated β
    exact ⟨Quot.mk _ (renumberBy g h d),
      isGenerated_classOf_wTF (valid_renumberBy g h (hd.valid (by decide))), by rw [hβ]; rfl⟩⟩

/-- The object with the vertices and the caps renumbered, in the renumbered kind. -/
noncomputable def renumberObj (g h : Equiv.Perm ℕ) {β : skeletonSig.Kind} (x : wTF.Obj β) :
    wTF.Obj (renumberKind g h β) :=
  ⟨renumberClass g h x.1, by
    obtain ⟨d, hd, -, hx, -⟩ := obj_generated x
    rw [hx]
    exact isGenerated_classOf_wTF (valid_renumberBy g h hd), by
    rw [skeleton_renumberClass, x.2.2]
    rfl⟩

/-- **A change of numbering is a bijection of foams**: however the vertices and the caps of a kind
are renumbered, the foams of the kind correspond one to one to those of the renumbered kind, by
renumbering. No hypothesis on the skeleton is made: closed components may occur. So the choice
of numbers has no effect but to name the edges. -/
theorem renumberObj_bijective (g h : Equiv.Perm ℕ) (β : skeletonSig.Kind) :
    Function.Bijective (renumberObj g h (β := β)) := by
  have hC : ∀ (g h : Equiv.Perm ℕ) (x : FoamClass WRel foamAux),
      renumberClass g.symm h.symm (renumberClass g h x) = x := by
    intro g h x
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (renumberBy_symm g h _)
  refine ⟨fun x y e => Subtype.ext ?_, fun y => ?_⟩
  · rw [← hC g h x.1, ← hC g h y.1]
    exact congrArg (renumberClass g.symm h.symm) (congrArg Subtype.val e)
  · obtain ⟨⟨d⟩, hg, hs⟩ := y
    refine ⟨⟨renumberClass g.symm h.symm (Quot.mk _ d), ?_, ?_⟩, Subtype.ext ?_⟩
    · obtain ⟨e, he, h1⟩ := hg
      rw [← h1]
      exact isGenerated_classOf_wTF (valid_renumberBy _ _ (he.valid (by decide)))
    · change renumberSkel g.symm h.symm (FoamClass.skeleton (Quot.mk _ d)) = _
      rw [hs]
      obtain ⟨⟨b⟩, hb⟩ := β
      exact congrArg (Quot.mk _) (renumberBy_symm g h b)
    · have := hC g.symm h.symm (Quot.mk _ d)
      rwa [Equiv.symm_symm, Equiv.symm_symm] at this

/-- An unzip removes no cap. -/
theorem caps_le_unzipAt {d : Diagram Bool} (hd : d.Valid) (ε : End) :
    d.caps ≤ (unzipAt ε d).caps := by
  have hE : ∀ v, (edgeUnzipFrom v d).caps = d.caps := fun v => by
    by_cases hu : ∃ v', EdgeUnzippable v v' d
    · exact (edgeUnzipFrom_spec hd.1 hu.choose_spec).2.2.2.1
    · rw [edgeUnzipFrom_of_not fun v' h => hu ⟨v', h⟩]
  have hU : (unzip ε d).caps = d.caps := by
    unfold WFoamB.unzip
    split
    · split_ifs
      · split
        · exact hE _
        · split_ifs
          · exact hE _
          · rfl
        · rfl
      · rfl
    · rfl
  unfold unzipAt
  split_ifs
  · rcases discUnzipOther_eq hd ε with ⟨h1, -⟩ | ⟨c, w, -, -, hcaps, -⟩
    · rw [h1]
    · omega
  · rw [hU]

/-- Renumbering commutes with the operations of `wTF`: with the action of every wiring diagram,
with the disjoint union with a foam on the right, and with the switch and the deletion at the
renamed end; the unzip at the renamed end is the unzip renumbered. -/
theorem renumberClass_op {g h : Equiv.Perm ℕ} {d : Diagram Bool} (hd : d.Valid)
    (hg : FixesFrom d.vertices.length g) (hh : FixesFrom d.caps h) :
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      FoamClass.rewire D (renumberClass g h (Quot.mk _ d)) =
        renumberClass g h (FoamClass.rewire D (Quot.mk _ d))) ∧
    (∀ e : Diagram Bool, e.Valid →
      (renumberClass g h (Quot.mk _ d)).juxt (Quot.mk _ e) =
        renumberClass g h (FoamClass.juxt (Quot.mk _ d) (Quot.mk _ e))) ∧
    (∀ ε, FoamClass.aux (Sum.inl (End.map id g h ε)) (renumberClass g h (Quot.mk _ d)) =
      renumberClass g h (FoamClass.aux (Sum.inl ε) (Quot.mk _ d))) ∧
    (∀ ε, FoamClass.aux (Sum.inr (Sum.inr (End.map id g h ε)))
        (renumberClass g h (Quot.mk _ d)) =
      renumberClass g h (FoamClass.aux (Sum.inr (Sum.inr ε)) (Quot.mk _ d))) ∧
    ∀ ε, ∃ g', FoamClass.aux (Sum.inr (Sum.inl (End.map id g h ε)))
        (renumberClass g h (Quot.mk _ d)) =
      renumberClass g' h (FoamClass.aux (Sum.inr (Sum.inl ε)) (Quot.mk _ d)) := by
  have hv := hd.permute hg hh
  have e0 : renumberClass g h (Quot.mk _ d) = Quot.mk _ (d.permute g h) :=
    congrArg (Quot.mk _) (renumberBy_of hd hg hh)
  rw [e0]
  refine ⟨fun ins out D => ?_, fun e he => ?_, fun ε => ?_, fun ε => ?_, fun ε => ?_⟩
  · refine congrArg (Quot.mk _) ?_
    rw [properOp_of_valid hv (hv.rewire D), properOp_of_valid hd (hd.rewire D), rewire_permute,
      renumberBy_of (hd.rewire D) (by rw [vertices_rewire]; exact hg)
        (by rw [caps_rewire]; exact hh)]
  · refine congrArg (Quot.mk _) ?_
    rw [properJuxt_of_valid hv he, properJuxt_of_valid hd he, juxt_permute_left hg hh,
      renumberBy_of (hd.juxt he) (hg.mono (by
        change _ ≤ (d.vertices ++ e.vertices).length
        simp)) (hh.mono (Nat.le_add_right _ _))]
  · refine congrArg (Quot.mk _) ?_
    rw [properOp_of_valid hv (valid_foamAux hv (Sum.inl _)),
      properOp_of_valid hd (valid_foamAux hd (Sum.inl _))]
    change switchEdge _ _ = renumberBy g h (switchEdge ε d)
    rw [renumberBy_of ((valid_switchEdge _ _).2 hd) (by rw [vertices_switchEdge]; exact hg)
      (by rw [caps_switchEdge]; exact hh)]
    exact switch_permute not ε d
  · refine congrArg (Quot.mk _) ?_
    rw [properOp_of_valid hv (valid_foamAux hv (Sum.inr (Sum.inr _))),
      properOp_of_valid hd (valid_foamAux hd (Sum.inr (Sum.inr _)))]
    change Diagram.delete _ _ = renumberBy g h (Diagram.delete ε d)
    rw [renumberBy_of (hd.delete ε) (by rw [vertices_delete]; exact hg)
      (by rw [caps_delete]; exact hh)]
    exact delete_permute ε d
  · obtain ⟨g', hg', e⟩ := exists_unzipAt_permute hd hg hh ε
    refine ⟨g', congrArg (Quot.mk _) ?_⟩
    rw [properOp_of_valid hv (valid_foamAux hv (Sum.inr (Sum.inl _))),
      properOp_of_valid hd (valid_foamAux hd (Sum.inr (Sum.inl _)))]
    change unzipAt _ _ = renumberBy g' h (unzipAt ε d)
    have hval : (unzipAt ε d).Valid := valid_foamAux hd (Sum.inr (Sum.inl ε))
    rw [e, renumberBy_of hval hg' (hh.mono (caps_le_unzipAt hd ε))]

/-- Renumbering on the classes of `wTFo`. -/
noncomputable def renumberClassO (g h : Equiv.Perm ℕ) :
    FoamClass ORel ofoamAux → FoamClass ORel ofoamAux :=
  Quot.map (renumberBy g h) fun _ _ hab => (cong_ofoamAux_iff isMoves_oRel splitSteps_oRel).2
    (renumberBy_edgeCong isMoves_oRel g h
      ((cong_ofoamAux_iff isMoves_oRel splitSteps_oRel).1 hab))

/-- Renumbering commutes with the operations of `wTFo` as well: with the action of every wiring
diagram, with the disjoint union with a foam on the right, and with the switch and the deletion at
the renamed end. -/
theorem renumberClassO_op {g h : Equiv.Perm ℕ} {d : Diagram Bool} (hd : d.Valid)
    (hg : FixesFrom d.vertices.length g) (hh : FixesFrom d.caps h) :
    (∀ (ins : List (List Bool)) (out : List Bool) (D : WiringDiagram ins out),
      FoamClass.rewire D (renumberClassO g h (Quot.mk _ d)) =
        renumberClassO g h (FoamClass.rewire D (Quot.mk _ d))) ∧
    (∀ e : Diagram Bool, e.Valid →
      (renumberClassO g h (Quot.mk _ d)).juxt (Quot.mk _ e) =
        renumberClassO g h (FoamClass.juxt (Quot.mk _ d) (Quot.mk _ e))) ∧
    (∀ ε, FoamClass.aux (Sum.inl (Sum.inl (End.map id g h ε)))
        (renumberClassO g h (Quot.mk _ d)) =
      renumberClassO g h (FoamClass.aux (Sum.inl (Sum.inl ε)) (Quot.mk _ d))) ∧
    ∀ ε, FoamClass.aux (Sum.inl (Sum.inr (Sum.inr (End.map id g h ε))))
        (renumberClassO g h (Quot.mk _ d)) =
      renumberClassO g h (FoamClass.aux (Sum.inl (Sum.inr (Sum.inr ε))) (Quot.mk _ d)) := by
  have hv := hd.permute hg hh
  have e0 : renumberClassO g h (Quot.mk _ d) = Quot.mk _ (d.permute g h) :=
    congrArg (Quot.mk _) (renumberBy_of hd hg hh)
  rw [e0]
  refine ⟨fun ins out D => ?_, fun e he => ?_, fun ε => ?_, fun ε => ?_⟩
  · refine congrArg (Quot.mk _) ?_
    rw [properOp_of_valid hv (hv.rewire D), properOp_of_valid hd (hd.rewire D), rewire_permute,
      renumberBy_of (hd.rewire D) (by rw [vertices_rewire]; exact hg)
        (by rw [caps_rewire]; exact hh)]
  · refine congrArg (Quot.mk _) ?_
    rw [properJuxt_of_valid hv he, properJuxt_of_valid hd he, juxt_permute_left hg hh,
      renumberBy_of (hd.juxt he) (hg.mono (by
        change _ ≤ (d.vertices ++ e.vertices).length
        simp)) (hh.mono (Nat.le_add_right _ _))]
  · refine congrArg (Quot.mk _) ?_
    rw [properOp_of_valid hv (valid_ofoamAux hv _), properOp_of_valid hd (valid_ofoamAux hd _)]
    change switchEdge _ _ = renumberBy g h (switchEdge ε d)
    rw [renumberBy_of ((valid_switchEdge _ _).2 hd) (by rw [vertices_switchEdge]; exact hg)
      (by rw [caps_switchEdge]; exact hh)]
    exact switch_permute not ε d
  · refine congrArg (Quot.mk _) ?_
    rw [properOp_of_valid hv (valid_ofoamAux hv _), properOp_of_valid hd (valid_ofoamAux hd _)]
    change Diagram.delete _ _ = renumberBy g h (Diagram.delete ε d)
    rw [renumberBy_of (hd.delete ε) (by rw [vertices_delete]; exact hg)
      (by rw [caps_delete]; exact hh)]
    exact delete_permute ε d

/-- The unzip at the renamed end is the unzip renumbered, with the same numbers of the caps. -/
theorem exists_renumberClassO_unzip {g h : Equiv.Perm ℕ} {d : Diagram Bool} (hd : d.Valid)
    (hg : FixesFrom d.vertices.length g) (hh : FixesFrom d.caps h) (ε : End) :
    ∃ g', FoamClass.aux (Sum.inl (Sum.inr (Sum.inl (End.map id g h ε))))
        (renumberClassO g h (Quot.mk _ d)) =
      renumberClassO g' h (FoamClass.aux (Sum.inl (Sum.inr (Sum.inl ε))) (Quot.mk _ d)) := by
  have hv := hd.permute hg hh
  rw [show renumberClassO g h (Quot.mk _ d) = Quot.mk _ (d.permute g h) from
    congrArg (Quot.mk _) (renumberBy_of hd hg hh)]
  obtain ⟨g', hg', e⟩ := exists_unzipAt_permute hd hg hh ε
  refine ⟨g', congrArg (Quot.mk _) ?_⟩
  rw [properOp_of_valid hv (valid_ofoamAux hv _), properOp_of_valid hd (valid_ofoamAux hd _)]
  change unzipAt _ _ = renumberBy g' h (unzipAt ε d)
  have hval : (unzipAt ε d).Valid := valid_foamAux hd (Sum.inr (Sum.inl ε))
  rw [e, renumberBy_of hval hg' (hh.mono (caps_le_unzipAt hd ε))]

/-- Renumbering on the skeleta of `wTFo`. -/
noncomputable def renumberSkelO (g h : Equiv.Perm ℕ) :
    Skeleton ORel ofoamAux → Skeleton ORel ofoamAux :=
  Quot.map (renumberBy g h) fun _ _ hab =>
    (cong_ofoamAux_iff isMoves_oRel.forget splitSteps_oRel_forget).2
      (renumberBy_edgeCong isMoves_oRel.forget g h
        ((cong_ofoamAux_iff isMoves_oRel.forget splitSteps_oRel_forget).1 hab))

/-- Renumbering keeps diagrams free of wens. -/
theorem wenFree_renumberBy (g h : Equiv.Perm ℕ) {d : Diagram Bool} (hw : d.WenFree) :
    (renumberBy g h d).WenFree := by
  unfold renumberBy
  split_ifs
  · change Mark.wen ∉ (d.mapEnds (End.map id g h)).words.flatten
    rw [words_mapEnds]
    exact hw
  · exact hw

/-- A generated class of `wTFo`, renumbered, is generated. -/
theorem isGenerated_renumberClassO (g h : Equiv.Perm ℕ) {x : FoamClass ORel ofoamAux}
    (hx : IsGenerated ORel ofoamAux (fun g => foamGen (Sum.inl g)) x) :
    IsGenerated ORel ofoamAux (fun g => foamGen (Sum.inl g)) (renumberClassO g h x) := by
  obtain ⟨d, hd, hw, rfl⟩ := isFoamData_wTFo.exists_rep hx
  exact isGenerated_classOf_wTFo (valid_renumberBy g h hd) (wenFree_renumberBy g h hw)

/-- The kind of `wTFo` with the vertices and the caps renumbered. -/
noncomputable def renumberKindO (g h : Equiv.Perm ℕ) (β : oSkeletonSig.Kind) : oSkeletonSig.Kind :=
  ⟨renumberSkelO g h β.1, by
    obtain ⟨x, hx, hs⟩ := β.2
    refine ⟨renumberClassO g h x, isGenerated_renumberClassO g h hx, ?_⟩
    rw [← hs]
    induction x using Quot.ind
    rfl⟩

/-- The object of `wTFo` with the vertices and the caps renumbered. -/
noncomputable def renumberObjO (g h : Equiv.Perm ℕ) {β : oSkeletonSig.Kind} (x : wTFo.Obj β) :
    wTFo.Obj (renumberKindO g h β) :=
  ⟨renumberClassO g h x.1, isGenerated_renumberClassO g h x.2.1, by
    obtain ⟨⟨d⟩, h1, h2⟩ := x
    exact congrArg (renumberSkelO g h) h2⟩

/-- The same for `wTFo`, where renumbering also commutes with wenjugation. -/
theorem renumberObjO_bijective (g h : Equiv.Perm ℕ) (β : oSkeletonSig.Kind) :
    Function.Bijective (renumberObjO g h (β := β)) ∧
    ∀ x : wTFo.Obj β, FoamClass.aux (Sum.inr ()) (renumberObjO g h x).1 =
      renumberClassO g h (FoamClass.aux (Sum.inr ()) x.1) := by
  have hC : ∀ (g h : Equiv.Perm ℕ) (x : FoamClass ORel ofoamAux),
      renumberClassO g.symm h.symm (renumberClassO g h x) = x := by
    intro g h x
    induction x using Quot.ind
    exact congrArg (Quot.mk _) (renumberBy_symm g h _)
  refine ⟨⟨fun x y e => Subtype.ext ?_, fun y => ?_⟩, fun x => ?_⟩
  · rw [← hC g h x.1, ← hC g h y.1]
    exact congrArg (renumberClassO g.symm h.symm) (congrArg Subtype.val e)
  · obtain ⟨⟨d⟩, hg, hs⟩ := y
    refine ⟨⟨renumberClassO g.symm h.symm (Quot.mk _ d),
      isGenerated_renumberClassO _ _ hg, ?_⟩, Subtype.ext ?_⟩
    · change renumberSkelO g.symm h.symm (FoamClass.skeleton (Quot.mk _ d)) = _
      rw [hs]
      obtain ⟨⟨b⟩, hb⟩ := β
      exact congrArg (Quot.mk _) (renumberBy_symm g h b)
    · have := hC g.symm h.symm (Quot.mk _ d)
      rwa [Equiv.symm_symm, Equiv.symm_symm] at this
  · obtain ⟨d, hd, -, hx⟩ := isFoamData_wTFo.exists_rep x.2.1
    change FoamClass.aux _ (renumberClassO g h x.1) = _
    rw [← hx]
    refine congrArg (Quot.mk _) ?_
    change properOp wenjugate _ = renumberBy g h (properOp wenjugate d)
    rw [properOp_of_valid (valid_renumberBy g h hd)
      (valid_wenjugate (valid_renumberBy g h hd)),
      properOp_of_valid hd (valid_wenjugate hd)]
    have hl : (wenjugate d).vertices.length = d.vertices.length := List.length_map ..
    by_cases e : FixesFrom d.vertices.length g ∧ FixesFrom d.caps h
    · rw [renumberBy_of hd e.1 e.2, renumberBy_of (valid_wenjugate hd) (hl ▸ e.1) e.2,
        wenjugate_permute e.1]
    · have h1 : renumberBy g h d = d := if_neg fun h' => e h'.2
      have h2 : renumberBy g h (wenjugate d) = wenjugate d :=
        if_neg fun h' => e ⟨hl ▸ h'.2.1, h'.2.2⟩
      rw [h1, h2]

/-! ### Where the auxiliary operations apply -/

/-- The relations keep the places where the auxiliary operations apply: related diagrams have
the same unzippable edges, the same unzippable capped edges and the same long strands.  So an
operation that returns a diagram unchanged does so on both sides of a relation, and the
identity there identifies nothing beyond the relation. -/
theorem defined_wRel {d d' : Diagram Bool} (h : WRel d d') :
    (∀ v v', EdgeUnzippable v v' d ↔ EdgeUnzippable v v' d') ∧
    (∀ v c, DiscUnzippable v c d ↔ DiscUnzippable v c d') ∧
    ∀ ε, (∃ i w j, d.strandAt ε = some (End.tangle i, w, End.tangle j)) ↔
      ∃ i w j, d'.strandAt ε = some (End.tangle i, w, End.tangle j) := by
  have hp := h.parityEq
  obtain ⟨hd, hd'⟩ := valid_of_wRel h
  refine ⟨hp.edgeUnzippable_iff hd.1 hd'.1, hp.discUnzippable_iff hd.1 hd'.1, ?_⟩
  have key : ∀ {a b : Diagram Bool}, a.edgeParities.Perm b.edgeParities → b.Valid → ∀ ε,
      (∃ i w j, a.strandAt ε = some (End.tangle i, w, End.tangle j)) →
        ∃ i w j, b.strandAt ε = some (End.tangle i, w, End.tangle j) := by
    rintro a b hperm hb ε ⟨i, w, j, hs⟩
    obtain ⟨hm, hε⟩ := ArrowFlow.strandAt_some hs
    have he : entry (End.twist a.vertices) (End.tangle i, w, End.tangle j) ∈ b.edgeParities :=
      hperm.mem_iff.1 (List.mem_map_of_mem hm)
    obtain ⟨⟨x, w', y⟩, ht, hkey⟩ := List.mem_map.1 he
    have h1 : x = End.tangle i := congrArg (fun k => k.1) hkey
    have h2 : y = End.tangle j := congrArg (fun k => k.2.2) hkey
    subst h1 h2
    exact ⟨i, w', j, ArrowFlow.strandAt_eq_some hb ht hε⟩
  exact fun ε => ⟨key hp.2.2.2 hd' ε, key hp.2.2.2.symm hd ε⟩

end WFoamB.FoamSanity
