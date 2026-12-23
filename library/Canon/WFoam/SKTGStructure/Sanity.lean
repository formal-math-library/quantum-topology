import Canon.WFoam.SKTGStructure
import Canon.WFoam.SignedKTG.Sanity
import Canon.Lemmas.WFoam.ChordRel.Graph
import Canon.Lemmas.WFoam.ChordRel.OnSkeleton
import Canon.Lemmas.WFoam.ChordRel.Renumber
import Canon.Lemmas.WFoam.SKTG.Chords
import Canon.Lemmas.WFoam.SKTG.FlowParity
import Canon.Lemmas.WFoam.SKTG.Generation
import Canon.Lemmas.WFoam.SKTG.Renumber
import Canon.Lemmas.WFoam.SKTG.RenumberLoops
import Canon.Lemmas.WFoam.SKTG.ToFoamIsotopy
import Canon.Lemmas.WFoam.FlowPairingCong
import Canon.Lemmas.WFoam.Valid

/-!
# Tests for the algebraic structure of signed knotted trivalent graphs

The skeleta forget the crossings and the order of listing of the edges and nothing else: the
signs of the vertices, the distinguished edges, the cyclic orders, the closed components and
the tangle ends tell skeleta apart. The knotted graphs are the isotopy classes of the plane
diagrams: diagrams related by a move are one graph, a kink is not undone, and knots and linked
nooses are told apart. The operations of the structure agree with the operations on diagrams and
are computed on examples: two bubbles are composed and unzipped to one bubble, edges are switched,
a trefoil is inserted into a strand, the noose is stuck onto a strand, two nooses are united, and
the right associator is stacked with the left one. The numbers of the vertices and closed components
only name edges and components: the exchange of two numbers is a bijection of the knotted graphs
with which the operations commute.
-/

namespace WFoamB

namespace SKTGStructureSanity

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

/-- A strand and a circle that are linked once: the strand passes over the circle and then
under it. -/
def hopf (a b : Bool) : Diagram Bool :=
  Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
    [[Mark.under 0, Mark.over 1]] [a, b]

/-- The bubble: an edge splits at the vertex `0` of sign `s` into two edges that merge at the
vertex `1` of sign `t`; at both vertices the single edge is distinguished, and the two edges
carry the words `w₁` (the edge on the right, from the leg `1` of the vertex `0`) and `w₂`. -/
def bubble (s t : Bool) (w₁ w₂ : List Mark) (cs : List Bool) : Diagram Bool :=
  Diagram.mk 2 [s, t] 0 [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, w₁, End.leg 1 2),
    (End.leg 0 2, w₂, End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] cs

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

/-! ### Skeleta -/

/-- An invariant of the skeleta: the tangle ends, the signs of the vertices, the number of
closed components, and whether the edge `e`, given by the legs at its two ends, is present. -/
def skeletonData (e : Strand) (x : SKTG.Skeleton) : ℕ × List Bool × ℕ × Bool :=
  Quot.lift (fun g : Diagram Unit => (g.ends, g.vertices, g.loops.length, decide (e ∈ g.strands)))
    (fun g g' h => by
      obtain ⟨h1, h2, -, -, h5, h6⟩ := h.2
      have hl : g'.loops.length = g.loops.length := by
        simpa using congrArg List.length h6
      simp [h1, h2, hl, h5.mem_iff])
    x

/-- The skeleton forgets the crossings and the order of listing: a kink of either sign and the
trefoil have the skeleton of the bare strand, the bubble with a kinked edge that of the
bubble, and the bubble listed in another order that of the bubble. -/
theorem skeleton_values (s : Bool) :
    skeletonOf (kink [Mark.over 0, Mark.under 0] s) = skeletonOf strand ∧
    skeletonOf (trefoil s s s) = skeletonOf strand ∧
    skeletonOf (bubble false true [Mark.over 0, Mark.under 0] [] [s]) =
      skeletonOf (bubble false true [] [] []) ∧
    skeletonOf (Diagram.mk 2 [false, true] 0
      (bubble false true [] [] []).strands.reverse [] []) =
      skeletonOf (bubble false true [] [] []) := by
  refine ⟨Quot.sound ?_, Quot.sound ?_, Quot.sound ?_, Quot.sound ?_⟩ <;> revert s <;>
    unfold SameSkeleton <;> decide

/-- The skeleta keep the tangle ends, the signs of the vertices, the distinguished edges, the
cyclic orders and the closed components. -/
theorem skeleton_distinguished :
    skeletonOf strand ≠ skeletonOf SKTG.nooseDiagram ∧
    skeletonOf (bubble false true [] [] []) ≠ skeletonOf (bubble true false [] [] []) ∧
    skeletonOf SKTG.nooseDiagram ≠
      skeletonOf (Diagram.mk 1 [false] 0
        [(End.leg 0 0, [], End.tangle 0), (End.leg 0 2, [], End.leg 0 1)] [] []) ∧
    skeletonOf SKTG.nooseDiagram ≠
      skeletonOf (Diagram.mk 1 [false] 0
        [(End.leg 0 1, [], End.tangle 0), (End.leg 0 0, [], End.leg 0 2)] [] []) ∧
    skeletonOf (hopf true true) ≠ skeletonOf strand := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · intro h
      have h' := congrArg (skeletonData (End.leg 0 1, [], End.leg 0 2)) h
      revert h'
      decide

/-! ### Knotted graphs -/

/-- Diagrams related by a move are diagrams of one knotted graph: the two kinks of one sign,
the closures of the two braids, and the ring before and after it is moved over the vertex. -/
theorem class_values (s : Bool) :
    (Quot.mk _ (kink [Mark.over 0, Mark.under 0] s) : SKTG.Class) =
      Quot.mk _ (kink [Mark.under 0, Mark.over 0] s) ∧
    (Quot.mk _ braidA : SKTG.Class) = Quot.mk _ braidB ∧
    (Quot.mk _ (ring true true false) : SKTG.Class) =
      Quot.mk _ (slide true 0 0 1 (ring true true false)) :=
  ⟨Quot.sound (Relation.EqvGen.rel _ _ (by revert s; decide)),
    Quot.sound (Relation.EqvGen.rel _ _ (by decide : Move braidA braidB)),
    Quot.sound (Relation.EqvGen.rel _ _ (by decide))⟩

/-- The number of tangle ends is an invariant of the knotted graphs. -/
theorem ends_eq_of_mk_eq {d d' : Diagram Bool} (h : (Quot.mk _ d : SKTG.Class) = Quot.mk _ d') :
    d.proper.ends = d'.proper.ends :=
  congrArg (fun x => (skeletonData (End.tangle 0, [], End.tangle 1) (Class.skeleton x)).1) h

/-- A knotted graph with its kind is determined by its class. -/
theorem eq_of_class_eq {x y : Σ β : sKTGSig.Kind, sKTG.Obj β} (h : x.2.1 = y.2.1) : x = y := by
  obtain ⟨⟨s, hs⟩, a, ha, e⟩ := x
  obtain ⟨⟨t, ht⟩, b, hb, e'⟩ := y
  obtain rfl : a = b := h
  obtain rfl : s = t := e.symm.trans e'
  rfl

/-- The knotted graphs are the isotopy classes of the plane diagrams: every object of every kind
is the graph of a plane diagram, and two plane diagrams give one graph exactly when they are
isotopic. -/
theorem obj_values :
    (∀ x : Σ β : sKTGSig.Kind, sKTG.Obj β, ∃ d h, x = ofDiagram d h) ∧
      ∀ (d d' : Diagram Bool) (h : IsDiagram d) (h' : IsDiagram d'),
        ofDiagram d h = ofDiagram d' h' ↔ Isotopic d d' := by
  refine ⟨fun x => ?_, fun d d' h h' =>
    ⟨fun e => Class.mk_eq_mk_iff.1 (congrArg (fun x => x.2.1) e), fun e =>
      eq_of_class_eq (Quot.sound e)⟩⟩
  obtain ⟨d, h, e⟩ := x.2.2.1
  exact ⟨d, h, eq_of_class_eq e.symm⟩

/-- The graphs are framed and knotted: a strand with a kink of either sign and the long trefoil are
other graphs than the bare strand of the same skeleton, and so is the bubble with a kink on one of
its two edges than the bare bubble. The sum over the crossings of the products of the values that a
flow modulo two gives to the two pieces tells them apart. -/
theorem class_ne (s : Bool) :
    (Quot.mk _ (kink [Mark.over 0, Mark.under 0] s) : SKTG.Class) ≠ Quot.mk _ strand ∧
    (Quot.mk _ (trefoil s s s) : SKTG.Class) ≠ Quot.mk _ strand ∧
    (Quot.mk _ (bubble false true [Mark.over 0, Mark.under 0] [] [s]) : SKTG.Class) ≠
      Quot.mk _ (bubble false true [] [] []) := by
  let one : End → ZMod 2 := fun _ => 1
  let cycle : End → ZMod 2 := fun e =>
    if e ∈ [End.leg 0 1, End.leg 1 2, End.leg 0 2, End.leg 1 1] then 1 else 0
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have hb : Parity.selfPairing one (fun _ => 0) (kink [Mark.over 0, Mark.under 0] s) ≠
        Parity.selfPairing one (fun _ => 0) strand := by
      clear h; revert s; decide +kernel
    exact hb (Parity.selfPairing_eq_of_isotopic (Class.mk_eq_mk_iff.1 h) _
      ⟨fun _ _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero v)⟩)
  · have hb : Parity.selfPairing one (fun _ => 0) (trefoil s s s) ≠
        Parity.selfPairing one (fun _ => 0) strand := by
      clear h; revert s; decide +kernel
    exact hb (Parity.selfPairing_eq_of_isotopic (Class.mk_eq_mk_iff.1 h) _
      ⟨fun _ _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero v)⟩)
  · have hb : Parity.selfPairing cycle (fun _ => 0)
        (bubble false true [Mark.over 0, Mark.under 0] [] [s]) ≠
        Parity.selfPairing cycle (fun _ => 0) (bubble false true [] [] []) := by
      clear h; revert s; decide +kernel
    refine hb (Parity.selfPairing_eq_of_isotopic (Class.mk_eq_mk_iff.1 h) _ ⟨?_, fun v hv => ?_⟩)
    · clear hb h; revert s; decide +kernel
    · obtain rfl | rfl : v = 0 ∨ v = 1 := by
        have : v < 2 := hv
        omega
      all_goals decide +kernel

/-- Knots of one framing are told apart: the long trefoil and the strand with three kinks of the
same signs are two graphs of one kind. -/
theorem trefoil_ne_threeKinks (s : Bool) :
    ∃ (h : IsDiagram (SKTGSanity.trefoil s s s)) (h' : IsDiagram (SKTGSanity.threeKinks s)),
      (ofDiagram _ h).1 = (ofDiagram _ h').1 ∧ ofDiagram _ h ≠ ofDiagram _ h' := by
  obtain ⟨⟨h, h', -, e⟩, hne⟩ := SKTGSanity.not_isotopic_trefoil s
  refine ⟨h, h', Subtype.ext ?_, fun e' => hne ((obj_values.2 _ _ h h').1 e')⟩
  show skeletonOf _ = skeletonOf _
  unfold skeletonOf
  rw [proper_eq h.1, proper_eq h'.1, e]

/-- Two nooses side by side, whose loops carry the words `w₁` and `w₂`. -/
def twoNooses (w₁ w₂ : List Mark) (cs : List Bool) : Diagram Bool :=
  Diagram.mk 2 [false, false] 0 [(End.leg 0 0, [], End.tangle 0), (End.leg 0 1, w₁, End.leg 0 2),
    (End.leg 1 0, [], End.tangle 1), (End.leg 1 1, w₂, End.leg 1 2)] [] cs

/-- A change of one crossing gives another graph: two nooses whose loops are linked become, when
one of the two crossings is changed, two nooses of which one loop lies over the other, and these
are the two nooses side by side. -/
theorem linkedNooses_ne :
    ofDiagram (twoNooses [Mark.over 0, Mark.over 1] [Mark.under 1, Mark.under 0] [false, true])
        (by decide) = ofDiagram (twoNooses [] [] []) (by decide) ∧
      ofDiagram (twoNooses [Mark.over 0, Mark.under 1] [Mark.over 1, Mark.under 0] [false, false])
        (by decide) ≠ ofDiagram (twoNooses [] [] []) (by decide) := by
  refine ⟨(obj_values.2 _ _ _ _).2 (.rel _ _ (by decide)), fun h => ?_⟩
  have hc := Quot.sound (cong_toFoam_of_isotopic ((obj_values.2 _ _ _ _).1 h))
  let f (v : ℕ) : End → ZMod 2 := fun e => if e = End.leg v 1 ∨ e = End.leg v 2 then 1 else 0
  have hf : ∀ u < 2, Parity.IsFlow (Parity.vertexSet (IsFoamOf.toFoam (twoNooses
      [Mark.over 0, Mark.under 1] [Mark.over 1, Mark.under 0] [false, false])))
      (IsFoamOf.toFoam (twoNooses [Mark.over 0, Mark.under 1] [Mark.over 1, Mark.under 0]
        [false, false])) (f u) := fun u hu => by
    have h2 : ∀ {k : ℕ}, k < 2 → k = 0 ∨ k = 1 := fun h => by omega
    refine ⟨?_, fun v hv => ?_⟩
    · rcases h2 hu with rfl | rfl <;> decide +kernel
    · rcases h2 hu with rfl | rfl <;> rcases h2 (show v < 2 from hv) with rfl | rfl <;>
        decide +kernel
  have e := FlowPairing.pairing_eq_of_mk_eq_orientable hc (hf 0 (by decide)) (hf 1 (by decide))
    fun c => rfl
  revert e
  decide +kernel

/-- There is one kind for each trivalent graph with one or two ends without caps and wens, the
signs, distinguished edges and cyclic orders at its vertices being arbitrary, and every kind is
the skeleton of a knotted graph. The bubble of two positive vertices, two crossed edges between
two vertices and a circle next to the noose are kinds; the empty graph and a strand with a wen
are none. -/
theorem exists_kind_iff {g : Diagram Unit} (hg : IsGraph g) :
    (∃ β : sKTGSig.Kind, β.1 = Quot.mk _ g) ↔
      g.caps = 0 ∧ Mark.wen ∉ g.marks ∧ (g.ends = 1 ∨ g.ends = 2) := by
  refine ⟨?_, fun h => ⟨⟨Quot.mk _ g, g, hg, h.1, h.2.1, h.2.2, rfl⟩, rfl⟩⟩
  rintro ⟨⟨s, g', hg', hc, hw, he, rfl⟩, e⟩
  exact ((ChordRel.isChordDiagram_iff_of_quot_eq e).1 ⟨hg'.1, hc, hw, he⟩).2

/-- Every kind of the signature is the skeleton of a knotted graph: every kind has an
object. -/
theorem nonempty_obj (β : sKTGSig.Kind) : Nonempty (sKTG.Obj β) := by
  obtain ⟨g, hg, hc, hw, he, hs⟩ := β.2
  have h := skeleton_induction (P := fun s => ∃ x : SKTG.Class, IsGen x ∧ x.skeleton = s)
    (fun i s ⟨x, hx, e⟩ => ⟨x.unary i, hx.unary i, by rw [Class.skeleton_unary i hx, e]⟩)
    (fun j g f _ _ _ ⟨x, hx, e⟩ ⟨y, hy, e'⟩ =>
      ⟨x.binary j y, hx.binary j hy, by rw [Class.skeleton_binary j hx hy, e, e']⟩)
    ⟨_, ⟨strand, by decide, rfl⟩, rfl⟩
    ⟨_, ⟨_, (by decide : IsDiagram bubbleDiagram), rfl⟩, rfl⟩
    ⟨true, _, ⟨_, (by decide : IsDiagram (twistDiagram true)), rfl⟩, rfl⟩
    ⟨_, ⟨_, isDiagram_associatorDiagram, rfl⟩, rfl⟩
    ⟨_, ⟨_, isDiagram_nooseDiagram, rfl⟩, rfl⟩
    ⟨_, ⟨_, (by decide : IsDiagram balloonDiagram), rfl⟩, rfl⟩
    hg hc hw he
  obtain ⟨x, hx, e⟩ := h
  exact ⟨⟨x, hx, e.trans hs⟩⟩

/-- The inputs and the output of the operation symbols: an operation with one input on the
kind `β` has the input `β` and its output is the skeleton that the operation makes of `β`;
an operation with two inputs has the two kinds as inputs, and its output is the skeleton
that the operation makes of them. -/
theorem sig_values (i : Op₁) (β : sKTGSig.Kind)
    (j : {j : Op₂ × SKTG.Kind × SKTG.Kind // Applies j.1 j.2.1 j.2.2}) :
    sKTGSig.dom (Sum.inl (i, β)) = [β] ∧
    (sKTGSig.cod (Sum.inl (i, β))).1 = SKTG.Skeleton.unary i β.1 ∧
    sKTGSig.dom (Sum.inr j) = [j.1.2.1, j.1.2.2] ∧
    (sKTGSig.cod (Sum.inr j)).1 = SKTG.Skeleton.binary j.1.1 j.1.2.1.1 j.1.2.2.1 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- On diagrams of knotted graphs the operations of the structure are those of
`WFoamB.SKTG.unary` and `WFoamB.SKTG.binary`. -/
theorem gauss_eq (i : Op₁) (j : Op₂) {d e : Diagram Bool} (hd : IsDiagram d)
    (he : IsDiagram e) : gaussUnary i d = unary i d ∧ glue j d e = binary j d e := by
  constructor
  · rcases i with (ε | k) | ε <;> simp [gaussUnary, unary, hd]
  · rcases j with x | u | x
    · simp [binary, hd, he]
    · rfl
    · simp [binary, hd, he]

/-- One object as the input of an operation with one input. -/
def single {β : sKTGSig.Kind} (x : sKTG.Obj β) : ∀ i : Fin [β].length, sKTG.Obj ([β].get i)
  | ⟨0, _⟩ => x

/-- Two objects as the inputs of an operation with two inputs. -/
def pair {β₁ β₂ : sKTGSig.Kind} (x : sKTG.Obj β₁) (y : sKTG.Obj β₂) :
    ∀ i : Fin [β₁, β₂].length, sKTG.Obj ([β₁, β₂].get i)
  | ⟨0, _⟩ => x
  | ⟨1, _⟩ => y

/-- The knotted graph of the bare strand. -/
def strandGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram strand (by decide)

/-- The knotted graph of the bubble, with a negative vertex below and a positive one above. -/
def bubbleGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram (bubble false true [] [] []) (by decide)

/-- An operation symbol with two inputs applied to the kinds of two plane diagrams that fit
it. -/
def binOp (j : Op₂)
    (x y : Σ β : sKTGSig.Kind, sKTG.Obj β) (h : Applies j x.1 y.1) : sKTGSig.Op :=
  Sum.inr ⟨(j, x.1, y.1), h⟩

/-- The operation with two inputs applies to the skeleta of two diagrams whose skeleta fit
it. -/
theorem applies_of_fits {j : Op₂} {d e : Diagram Bool} (hd : IsDiagram d) (he : IsDiagram e)
    (h : Fits j (d.skeleton : Diagram Unit) (e.skeleton : Diagram Unit)) :
    Applies j (ofDiagram d hd).1 (ofDiagram e he).1 :=
  ⟨d.skeleton, e.skeleton, isGraph_skeleton hd.1, isGraph_skeleton he.1, h,
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq hd.1)).symm,
    (congrArg (fun x => Quot.mk _ x.skeleton) (proper_eq he.1)).symm⟩

/-- The bubble can be inserted into the edge above the bubble. -/
theorem applies_insert :
    Applies (Sum.inl (Sum.inl (End.tangle 1))) bubbleGraph.1 bubbleGraph.1 :=
  applies_of_fits (by decide) (by decide)
    (show (((bubble false true [] [] []).skeleton : Diagram Unit).strandAt (End.tangle 1)).isSome ∧
      Insertable ((bubble false true [] [] []).skeleton : Diagram Unit) by decide)

/-- Two bubbles one after the other, as the insertion of the bubble into the bubble. -/
noncomputable def twoBubblesGraph :
    sKTG.Obj (sKTGSig.cod (binOp _ bubbleGraph bubbleGraph applies_insert)) :=
  sKTG.op (binOp _ bubbleGraph bubbleGraph applies_insert) (pair bubbleGraph.2 bubbleGraph.2)

/-- Composing two bubbles and then unzipping gives a single bubble: the unzip of the
edge between the two bubbles of the insertion of the bubble into the bubble is the bubble. -/
theorem unzip_twoBubblesGraph :
    twoBubblesGraph.1 = Quot.mk _ (twoBubbles [] [] []) ∧
    (sKTG.op (Sum.inl (Sum.inr (End.leg 1 0), sKTGSig.cod
      (binOp _ bubbleGraph bubbleGraph applies_insert))) (single twoBubblesGraph)).1 =
      bubbleGraph.2.1 := by
  have h1 : (Quot.mk _ (glue (Sum.inl (Sum.inl (End.tangle 1)))
      (bubble false true [] [] []) (bubble false true [] [] [])) : SKTG.Class) =
        Quot.mk _ (twoBubbles [] [] []) :=
    Quot.sound (Relation.EqvGen.rel _ _ (by decide))
  have hg : IsDiagram (bubble false true [] [] []) := by decide
  have h2 : twoBubblesGraph.1 = Quot.mk _ (twoBubbles [] [] []) :=
    (Class.binary_mk _ hg hg).trans h1
  refine ⟨h2, ?_⟩
  change Class.unary (Sum.inr (End.leg 1 0)) twoBubblesGraph.1 = _
  rw [h2]
  exact Quot.sound (Relation.EqvGen.rel _ _ (by decide))

/-- The graph that the unzip of the edge between the two bubbles makes of a diagram. -/
noncomputable def unzipMiddle (d : Diagram Bool) (hd : IsDiagram d) : SKTG.Class :=
  (sKTG.op (Sum.inl (Sum.inr (End.leg 1 0), (ofDiagram d hd).1)) (single (ofDiagram d hd).2)).1

/-- The unzip of an edge with crossings: a positive kink on the edge between two bubbles
becomes four positive crossings, of which each copy has one with itself and two with the other
copy; a circle linked once with the edge becomes linked once with each copy, meeting the copies
in the order in which they lie side by side. The unzipped kink is another graph than the
unzip of the edge without crossings: the operation does not forget the crossings. -/
theorem op_unzip_crossings :
    gaussUnary (Sum.inr (End.leg 1 0))
        (twoBubbles [Mark.over 0, Mark.under 0] [true] []) =
      Diagram.mk 2 [false, true] 0
        [(End.leg 0 1, [Mark.over 2, Mark.over 0, Mark.under 0, Mark.under 1], End.leg 1 2),
          (End.leg 0 2, [Mark.over 3, Mark.over 1, Mark.under 2, Mark.under 3], End.leg 1 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)]
        [] [true, true, true, true] ∧
    unzipMiddle (twoBubbles [Mark.over 0, Mark.under 0] [true] []) (by decide) =
      Quot.mk _ (Diagram.mk 2 [false, true] 0
        [(End.leg 0 1, [Mark.over 2, Mark.over 0, Mark.under 0, Mark.under 1], End.leg 1 2),
          (End.leg 0 2, [Mark.over 3, Mark.over 1, Mark.under 2, Mark.under 3], End.leg 1 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)]
        [] [true, true, true, true]) ∧
    gaussUnary (Sum.inr (End.leg 1 0))
        (twoBubbles [Mark.over 0, Mark.under 1] [true, true] [[Mark.under 0, Mark.over 1]]) =
      Diagram.mk 2 [false, true] 0
        [(End.leg 0 1, [Mark.over 0, Mark.under 1], End.leg 1 2),
          (End.leg 0 2, [Mark.over 2, Mark.under 3], End.leg 1 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)]
        [[Mark.under 0, Mark.under 2, Mark.over 3, Mark.over 1]] [true, true, true, true] ∧
    unzipMiddle (twoBubbles [Mark.over 0, Mark.under 1] [true, true]
        [[Mark.under 0, Mark.over 1]]) (by decide) =
      Quot.mk _ (Diagram.mk 2 [false, true] 0
        [(End.leg 0 1, [Mark.over 0, Mark.under 1], End.leg 1 2),
          (End.leg 0 2, [Mark.over 2, Mark.under 3], End.leg 1 1),
          (End.tangle 0, [], End.leg 0 0), (End.leg 1 0, [], End.tangle 1)]
        [[Mark.under 0, Mark.under 2, Mark.over 3, Mark.over 1]] [true, true, true, true]) ∧
    unzipMiddle (twoBubbles [Mark.over 0, Mark.under 0] [true] []) (by decide) ≠
      unzipMiddle (twoBubbles [] [] []) (by decide) := by
  refine ⟨by decide +kernel, congrArg (Quot.mk _) (by decide +kernel), by decide +kernel,
    congrArg (Quot.mk _) (by decide +kernel), fun h => ?_⟩
  let f : End → ZMod 2 := fun e => if e ∈ [End.tangle 0, End.leg 0 0, End.leg 0 1, End.leg 1 2,
    End.leg 1 0, End.tangle 1] then 1 else 0
  let d (w : List Mark) (cs : List Bool) : Diagram Bool :=
    gaussUnary (Sum.inr (End.leg 1 0)) (twoBubbles w cs [])
  have hb : Parity.selfPairing f (fun _ => 0) (d [Mark.over 0, Mark.under 0] [true]) ≠
      Parity.selfPairing f (fun _ => 0) (d [] []) := by
    clear h; decide +kernel
  refine hb (Parity.selfPairing_eq_of_isotopic (Class.mk_eq_mk_iff.1 h) _ ⟨?_, fun v hv => ?_⟩)
  · clear hb h; decide +kernel
  · have hn : (d [Mark.over 0, Mark.under 0] [true]).vertices.length = 2 := by
      clear hb h hv; decide +kernel
    obtain rfl | rfl : v = 0 ∨ v = 1 := by
      have : v < 2 := hn ▸ hv
      omega
    all_goals decide +kernel

/-- The unzip of an edge at the end `ε` leaves the graph of the diagram `d` as it is, with its
skeleton. -/
def UnzipKeeps (d : Diagram Bool) (hd : IsDiagram d) (ε : End) : Prop :=
  (sKTG.op (Sum.inl (Sum.inr ε, (ofDiagram d hd).1)) (single (ofDiagram d hd).2)).1 =
      Quot.mk _ d ∧
    sKTGSig.cod (Sum.inl (Sum.inr ε, (ofDiagram d hd).1)) = (ofDiagram d hd).1

/-- An unzip that the source does not allow is the identity of the structure: at an edge that
is not distinguished at the named vertex, between two vertices of one sign, against the
directions of the edges next to it, and at an edge that runs to a tangle end. -/
theorem op_unzip_illegal :
    UnzipKeeps (twoBubbles [] [] []) (by decide) (End.leg 1 1) ∧
    UnzipKeeps ((twoBubbles [] [] []).setVertices [false, true, true, true]) (by decide)
      (End.leg 1 0) ∧
    UnzipKeeps (Diagram.switch not (End.leg 0 1) (twoBubbles [] [] [])) (by decide)
      (End.leg 1 0) ∧
    UnzipKeeps (twoBubbles [] [] []) (by decide) (End.leg 0 0) := by
  have key : ∀ (d : Diagram Bool) (hd : IsDiagram d) (ε : End),
      gaussUnary (Sum.inr ε) d = d → UnzipKeeps d hd ε := fun d hd ε h => by
    refine ⟨congrArg (Quot.mk _) h, Subtype.ext ?_⟩
    show SKTG.Skeleton.unary (Sum.inr ε) (skeletonOf d) = skeletonOf d
    rw [← skeletonOf_gaussUnary _ hd, h]
  refine ⟨key _ _ _ ?_, key _ _ _ ?_, key _ _ _ ?_, key _ _ _ ?_⟩ <;> decide +kernel

/-- The source has the operation with one input `i` for the diagram `d`: an orientation switch
names an edge or a closed component; an unzip names, by one of its two ends, an edge that joins the
distinguished legs of two vertices and can be unzipped. -/
def MayApply : Op₁ → Diagram Bool → Prop
  | Sum.inl (Sum.inl ε), d => (d.strandAt ε).isSome
  | Sum.inl (Sum.inr k), d => k < d.loops.length
  | Sum.inr ε, d => ∃ v v' w, (End.leg v 0, w, End.leg v' 0) ∈ d.strands ∧
      (ε = End.leg v 0 ∨ ε = End.leg v' 0) ∧ Unzippable v v' d

/-- Where the source has no operation with one input, that of the structure is the identity, on
every knotted graph of every skeleton. -/
theorem op_eq_self {i : Op₁} {d : Diagram Bool} (hd : IsDiagram d) (h : ¬ MayApply i d) :
    (⟨_, sKTG.op (Sum.inl (i, (ofDiagram d hd).1)) (single (ofDiagram d hd).2)⟩ :
      Σ β : sKTGSig.Kind, sKTG.Obj β) = ofDiagram d hd := by
  refine eq_of_class_eq (congrArg (Quot.mk _) (show gaussUnary i d = d from ?_))
  rcases i with (ε | k) | ε
  · show SKTG.switchWith not ε d = d
    unfold SKTG.switchWith
    rw [Option.not_isSome_iff_eq_none.1 h]
  · show SKTG.switchLoop not k d = d
    unfold SKTG.switchLoop
    rw [List.getElem?_eq_none (not_lt.1 h)]
  have hf : ∀ v, (ε = End.leg v 0 ∨ ∃ w, (End.leg v 0, w, ε) ∈ d.strands) →
      SKTG.unzipFrom v d = d := fun v hv => by
    unfold SKTG.unzipFrom
    split
    · rename_i a w v' l e
      refine if_neg fun ⟨hl, hu⟩ => ?_
      have ha : a = End.leg v 0 := by simpa using List.find?_some e
      subst hl ha
      refine h ⟨v, v', w, List.mem_of_find?_eq_some e, hv.imp_right ?_, hu⟩
      rintro ⟨w', hm⟩
      have e' := strandFrom_eq_some_of_mem (HasSkeleton.nodup_starts hd.1.1) hm
      rw [e] at e'
      exact (congrArg (fun s => s.2.2) (Option.some.inj e')).symm
    · rfl
  show SKTG.unzip ε d = d
  unfold SKTG.unzip
  split
  · rename_i v l
    split_ifs with hl
    · subst hl
      split
      · exact hf _ (Or.inl rfl)
      · rename_i v' l' w t h1 h2
        split_ifs with hl'
        · subst hl'
          have ht : t = End.leg v 0 := by simpa using List.find?_some h2
          subst ht
          exact hf _ (Or.inr ⟨_, List.mem_of_find?_eq_some h2⟩)
        · rfl
      · rfl
    · rfl
  · rfl

/-- The orientation switch as an operation of the structure: on the bubble, switching one of
the two edges between the vertices changes the signs of both vertices. -/
theorem op_switch :
    (sKTG.op (Sum.inl (Sum.inl (Sum.inl (End.leg 0 1)), bubbleGraph.1)) (single bubbleGraph.2)).1 =
      Quot.mk _ (Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 0),
        (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1)] [] []) :=
  congrArg (Quot.mk _) (show gaussUnary (Sum.inl (Sum.inl (End.leg 0 1)))
    (bubble false true [] [] []) = _ by decide)

/-- The strand linked once with a circle, as a knotted graph. -/
def hopfGraph : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram (hopf true true) (by decide)

/-- The orientation switch of a closed component as an operation of the structure: on the
strand linked once with a circle, the circle is reversed and the two crossings change sign. -/
theorem op_switchLoop :
    (sKTG.op (Sum.inl (Sum.inl (Sum.inr 0), hopfGraph.1)) (single hopfGraph.2)).1 =
      Quot.mk _ (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 1], End.tangle 1)]
        [[Mark.over 1, Mark.under 0]] [false, false]) :=
  congrArg (Quot.mk _) (show gaussUnary (Sum.inl (Sum.inr 0)) (hopf true true) = _ by decide)

/-- The noose can be stuck onto the circle linked with the strand and onto the strand, and two
nooses have a disjoint union. -/
theorem applies_noose (sg : Bool) :
    Applies (Sum.inr (Sum.inr (Sum.inr 0, sg))) hopfGraph.1 sKTG.noose.1 ∧
    Applies (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), sg))) strandGraph.1 sKTG.noose.1 ∧
    Applies (Sum.inr (Sum.inl ())) sKTG.noose.1 sKTG.noose.1 :=
  ⟨applies_of_fits (by decide) (by decide)
      (show 0 < ((hopf true true).skeleton : Diagram Unit).loops.length ∧
        ((SKTG.nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 by decide),
    applies_of_fits (by decide) (by decide)
      (show ((strand.skeleton : Diagram Unit).strandAt (End.tangle 0)).isSome ∧
        ((SKTG.nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 by decide),
    applies_of_fits (by decide) (by decide)
      (show ((SKTG.nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 ∧
        ((SKTG.nooseDiagram : Diagram Bool).skeleton : Diagram Unit).ends = 1 by decide)⟩

/-- The operations with two inputs apply only to skeleta that fit them: two tangles with two
ends have no disjoint union, and the noose, which has one end, cannot be inserted into an
edge. -/
theorem not_applies :
    ¬ Applies (Sum.inr (Sum.inl ())) strandGraph.1 strandGraph.1 ∧
    ¬ Applies (Sum.inl (Sum.inl (End.tangle 0))) strandGraph.1 sKTG.noose.1 := by
  constructor
  · rintro ⟨a, b, -, -, hfit, hsa, -⟩
    have h1 : a.ends = 2 :=
      congrArg (fun x => (skeletonData (End.tangle 0, [], End.tangle 1) x).1) hsa
    exact absurd (h1.symm.trans hfit.1) (by decide)
  · rintro ⟨a, b, -, -, hfit, -, hsb⟩
    have h1 : b.ends = 1 :=
      congrArg (fun x => (skeletonData (End.tangle 0, [], End.tangle 1) x).1) hsb
    exact absurd (h1.symm.trans hfit.2.1) (by decide)

/-- The stick-on and the disjoint union as operations of the structure: the noose stuck onto
the strand from the right at a positive vertex whose distinguished edge leaves it, and the
disjoint union of two nooses. -/
theorem op_stick_union :
    (sKTG.op (binOp _ strandGraph sKTG.noose (applies_noose true).2.1)
      (pair strandGraph.2 sKTG.noose.2)).1 =
      Quot.mk _ (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 1 1),
        (End.leg 1 0, [], End.tangle 1), (End.leg 0 0, [], End.leg 1 2),
        (End.leg 0 1, [], End.leg 0 2)] [] []) ∧
    (sKTG.op (binOp _ sKTG.noose sKTG.noose (applies_noose true).2.2)
      (pair sKTG.noose.2 sKTG.noose.2)).1 =
      Quot.mk _ (Diagram.mk 2 [false, false] 0 [(End.leg 0 0, [], End.tangle 0),
        (End.leg 0 1, [], End.leg 0 2), (End.leg 1 0, [], End.tangle 1),
        (End.leg 1 1, [], End.leg 1 2)] [] []) :=
  ⟨(Class.binary_mk _ (by decide : IsDiagram strand) isDiagram_nooseDiagram).trans
      (congrArg (Quot.mk _) (show glue (Sum.inr (Sum.inr (Sum.inl (End.tangle 0), true))) strand
        SKTG.nooseDiagram = _ by decide)),
    (Class.binary_mk _ isDiagram_nooseDiagram isDiagram_nooseDiagram).trans
      (congrArg (Quot.mk _) (show glue (Sum.inr (Sum.inl ())) SKTG.nooseDiagram
        SKTG.nooseDiagram = _ by decide))⟩

/-- The long trefoil with three crossings of sign `s`, as a knotted graph. -/
def trefoilGraph (s : Bool) : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ofDiagram (trefoil s s s) (by revert s; decide)

/-- The strand can be inserted into itself, and the trefoil and the strand into each other. -/
theorem applies_trefoil (s : Bool) :
    Applies (Sum.inl (Sum.inl (End.tangle 0))) strandGraph.1 strandGraph.1 ∧
    Applies (Sum.inl (Sum.inl (End.tangle 0))) strandGraph.1 (trefoilGraph s).1 ∧
    Applies (Sum.inl (Sum.inl (End.tangle 0))) (trefoilGraph s).1 strandGraph.1 := by
  have e : (trefoilGraph s).1 = strandGraph.1 := Subtype.ext (skeleton_values s).2.1
  have h : Applies (Sum.inl (Sum.inl (End.tangle 0))) strandGraph.1 strandGraph.1 :=
    applies_of_fits (by decide) (by decide)
      (show ((strand.skeleton : Diagram Unit).strandAt (End.tangle 0)).isSome ∧
        Insertable (strand.skeleton : Diagram Unit) by decide)
  rw [e]
  exact ⟨h, h, h⟩

/-- The insertion as an operation of the structure keeps the crossings of both tangles: the
insertion of the trefoil into the strand and that of the strand into the trefoil are the trefoil,
while the insertion of the strand into the strand, a graph of the same kind, is the strand. -/
theorem op_insert_trefoil (s : Bool) :
    (sKTG.op (binOp _ strandGraph (trefoilGraph s) (applies_trefoil s).2.1)
      (pair strandGraph.2 (trefoilGraph s).2)).1 = (trefoilGraph s).2.1 ∧
    (sKTG.op (binOp _ (trefoilGraph s) strandGraph (applies_trefoil s).2.2)
      (pair (trefoilGraph s).2 strandGraph.2)).1 = (trefoilGraph s).2.1 ∧
    (sKTG.op (binOp _ strandGraph strandGraph (applies_trefoil s).1)
      (pair strandGraph.2 strandGraph.2)).1 = strandGraph.2.1 ∧
    (trefoilGraph s).1 = strandGraph.1 ∧ (trefoilGraph s).2.1 ≠ strandGraph.2.1 := by
  have hs : IsDiagram strand := by decide
  have ht : IsDiagram (trefoil s s s) := by revert s; decide
  refine ⟨(Class.binary_mk _ hs ht).trans (congrArg (Quot.mk _) ?_),
    (Class.binary_mk _ ht hs).trans (congrArg (Quot.mk _) ?_),
    (Class.binary_mk _ hs hs).trans (congrArg (Quot.mk _) ?_),
    Subtype.ext (skeleton_values s).2.1, (class_ne s).2.1⟩
  · show glue (Sum.inl (Sum.inl (End.tangle 0))) strand (trefoil s s s) = trefoil s s s
    clear ht; revert s; decide
  · show glue (Sum.inl (Sum.inl (End.tangle 0))) (trefoil s s s) strand = trefoil s s s
    clear ht; revert s; decide
  · show glue (Sum.inl (Sum.inl (End.tangle 0))) strand strand = strand
    decide

/-- The operations on diagrams respect isotopy: an operation with one input gives plane diagrams
of one knotted graph for isotopic plane diagrams, and so does one with two inputs, inserted, united
or stuck on. -/
theorem glue_class (i : Op₁) (j : Op₂) {d d' e e' : Diagram Bool} (hd : IsDiagram d)
    (he : IsDiagram e) (h : Isotopic d d') (h' : Isotopic e e') :
    (IsDiagram (gaussUnary i d) ∧ Isotopic (gaussUnary i d) (gaussUnary i d')) ∧
      IsDiagram (glue j d e) ∧ Isotopic (glue j d e) (glue j d' e') :=
  ⟨⟨hd.gaussUnary i, h.gaussUnary i⟩, hd.glue he j, Isotopic.glue hd he h h' j⟩

/-! ### The noose and the right associator -/

/-- The noose is the vertex drawn `Y` with all edges pointing up and the upper one
distinguished, which is positive, with its first strand reversed and the two lower ends joined:
reversing that strand makes the vertex negative and lets the two ends join. The balloon, made
in the same way from the negative vertex drawn `λ` with its second strand reversed, has a
positive vertex and is another graph. Neither switching the stem nor switching the loop of the
noose changes the sign of its vertex. -/
theorem noose_eq_switch_merge :
    sKTG.noose.2.1 = Quot.mk _ (SKTG.nooseDiagram : Diagram Bool) ∧
    Relisted (contract 1 2 (SKTG.switch (End.leg 0 1) (Diagram.mk 3 [true] 0
        [(End.tangle 1, [], End.leg 0 1), (End.tangle 2, [], End.leg 0 2),
          (End.leg 0 0, [], End.tangle 0)] [] [])))
      (SKTG.nooseDiagram : Diagram Bool) ∧
    (contract 1 2 (SKTG.switch (End.leg 0 1) (Diagram.mk 3 [false] 0
        [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.tangle 2),
          (End.leg 0 2, [], End.tangle 1)] [] []))).vertices = [true] ∧
    (unary (Sum.inl (Sum.inl (End.tangle 0)))
      (SKTG.nooseDiagram : Diagram Bool)).vertices = [false] ∧
    (unary (Sum.inl (Sum.inl (End.leg 0 1)))
      (SKTG.nooseDiagram : Diagram Bool)).vertices = [false] := by
  refine ⟨rfl, ?_⟩
  decide

/-- The left associator, drawn from bottom to top: the splits `1(23)` and `23`, then the merges
`12` and `(12)3`. -/
def leftAssociatorDiagram : Diagram Bool :=
  Diagram.mk 2 [false, false, true, true] 0
    [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.leg 1 0),
      (End.leg 0 2, [], End.leg 2 1), (End.leg 1 1, [], End.leg 3 2),
      (End.leg 1 2, [], End.leg 2 2), (End.leg 2 0, [], End.leg 3 1),
      (End.leg 3 0, [], End.tangle 1)] [] []

/-- The right and the left associator are inverse to each other. The left one stacked on the
right one, with the two edges between them unzipped, is the parenthesization `(12)3` without
change: a bubble inserted into the left strand of a bubble, with the vertices renumbered.
Stacked the other way they give a bubble in the right strand of a bubble, `1(23)`. The two
parenthesizations are different diagrams. -/
theorem rightAssociator_stack :
    sKTG.rightAssociator.2.1 = Quot.mk _ (SKTG.associatorDiagram : Diagram Bool) ∧
    Relisted
      (unary (Sum.inr (End.leg 2 0)) (unary (Sum.inr (End.leg 3 0))
        (binary (Sum.inl (Sum.inl (End.tangle 1))) SKTG.associatorDiagram
          leftAssociatorDiagram)))
      (((binary (Sum.inl (Sum.inl (End.leg 0 2))) (bubble false true [] [] [])
        (bubble false true [] [] [])).mapEnds (End.map id ([0, 3, 1, 2].getD · 0) id)).setVertices
          [false, false, true, true]) ∧
    Relisted
      (unary (Sum.inr (End.leg 2 0)) (unary (Sum.inr (End.leg 3 0))
        (binary (Sum.inl (Sum.inl (End.tangle 1))) leftAssociatorDiagram
          SKTG.associatorDiagram)))
      (((binary (Sum.inl (Sum.inl (End.leg 0 1))) (bubble false true [] [] [])
        (bubble false true [] [] [])).mapEnds (End.map id ([0, 3, 1, 2].getD · 0) id)).setVertices
          [false, false, true, true]) ∧
    ¬ Relisted
      (binary (Sum.inl (Sum.inl (End.leg 0 2))) (bubble false true [] [] [])
        (bubble false true [] [] []))
      (binary (Sum.inl (Sum.inl (End.leg 0 1))) (bubble false true [] [] [])
        (bubble false true [] [] [])) := by
  refine ⟨rfl, ?_⟩
  decide +kernel

/-- The noose, the right associator and the left associator have different skeleta, and so
do the noose and the disjoint union of two nooses. -/
theorem noose_ne_rightAssociator :
    sKTG.noose.1 ≠ sKTG.rightAssociator.1 ∧
    sKTG.noose.1 ≠ sKTGSig.cod (binOp _ sKTG.noose sKTG.noose (applies_noose true).2.2) ∧
    sKTG.rightAssociator.1 ≠ (ofDiagram leftAssociatorDiagram (by decide)).1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · intro h
      have h' := congrArg (fun x => skeletonData (End.leg 0 2, [], End.leg 1 0) x.1) h
      revert h'
      decide

/-! ### Gluing -/

/-- The graph without crossings under a plane diagram is a chord diagram without chords. -/
theorem isChordDiagram_skeleton {d : Diagram Bool} (hd : IsDiagram d) :
    ChordRel.IsChordDiagram (d.skeleton : Diagram Unit) := by
  refine ⟨(SKTG.isGraph_skeleton hd.1).1, hd.2.1, fun h => hd.2.2.1 ?_, hd.2.2.2.1⟩
  rcases Diagram.mem_marks.1 h with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hs
    exact Diagram.mem_marks.2 (Or.inl ⟨t, ht, (List.mem_filter.1 hx).1⟩)
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hw
    exact Diagram.mem_marks.2 (Or.inr ⟨u, hu, (List.mem_filter.1 hx).1⟩)

/-- An insertion, a disjoint union or a stick-on of diagrams of knotted graphs is a Gauss
diagram of a long trivalent graph: every end is the end of one edge, every crossing is passed
once over and once under, and there are one or two tangle ends, no caps and no wens; its graph
without crossings is the gluing of the two graphs without crossings. -/
theorem glue_valid (j : Op₂) {T S : Diagram Bool} (hT : IsDiagram T) (hS : IsDiagram S) :
    (glue j T S).Valid ∧ (glue j T S).caps = 0 ∧ Mark.wen ∉ (glue j T S).marks ∧
      ((glue j T S).ends = 1 ∨ (glue j T S).ends = 2) ∧
      ((glue j T S).skeleton : Diagram Unit) = glue j T.skeleton S.skeleton := by
  have e := SKTG.skeleton_glue j hT.1.1 S
  have h := ChordRel.isChordDiagram_glue_graph j (isChordDiagram_skeleton hT)
    (isChordDiagram_skeleton hS)
  rw [← e] at h
  refine ⟨⟨(SKTG.hasSkeleton_skeleton _).1 h.1.1, SKTG.hasChords_glue j hT.1 hS.1⟩, h.2.1,
    fun hw => h.2.2.1 ?_, h.2.2.2, e⟩
  rcases Diagram.mem_marks.1 hw with ⟨s, hs, hx⟩ | ⟨w, hw, hx⟩
  · exact Diagram.mem_marks.2 (Or.inl ⟨_, List.mem_map.2 ⟨s, hs, rfl⟩,
      List.mem_filter.2 ⟨hx, by simp⟩⟩)
  · exact Diagram.mem_marks.2 (Or.inr ⟨_, List.mem_map.2 ⟨w, hw, rfl⟩,
      List.mem_filter.2 ⟨hx, by simp⟩⟩)

/-! ### The numbers of the vertices and of the closed components -/

/-- The result of an operation with one input on a knotted graph of any kind. -/
def applyOne (j : Op₁) (x : Σ β : sKTGSig.Kind, sKTG.Obj β) : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ⟨_, sKTG.op (Sum.inl (j, x.1)) (single x.2)⟩

/-- The result of an operation with two inputs on two knotted graphs whose kinds it applies to. -/
def applyTwo (k : Op₂) (x y : Σ β : sKTGSig.Kind, sKTG.Obj β) (h : Applies k x.1 y.1) :
    Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ⟨_, sKTG.op (binOp k x y h) (pair x.2 y.2)⟩

/-- The changes `f i` of the numbers in a diagram, under which the operations `j` and `k` at an edge
or closed component get the new names `r i j` and `s i k`, are **isomorphisms of kinds**: they carry
the knotted graphs of a kind to those of one kind, are their own inverses, and carry the results of
the operations of `sKTG` to the results of the operations with the new names, which apply when those
do. A change `f i` exchanges the numbers `i` and `i + 1`; `n` counts the numbers in a diagram. -/
def ChangesNames (f : ℕ → Diagram Bool → Diagram Bool) (n : Diagram Bool → ℕ)
    (r : ℕ → Op₁ → Op₁) (s : ℕ → Op₂ → Op₂) : Prop :=
  ∃ F : ℕ → (Σ β : sKTGSig.Kind, sKTG.Obj β) → Σ β : sKTGSig.Kind, sKTG.Obj β,
    (∀ i, Function.Involutive (F i)) ∧ (∀ i x y, x.1 = y.1 → (F i x).1 = (F i y).1) ∧
    ∀ i d (h : IsDiagram d), (∃ h', F i (ofDiagram d h) = ofDiagram (f i d) h') ∧
      (i + 1 < n d →
        (∀ j, ∃ i', applyOne (r i j) (F i (ofDiagram d h)) = F i' (applyOne j (ofDiagram d h))) ∧
        ∀ k y,
          (∀ a, ∃ a' i', applyTwo (s i k) (F i (ofDiagram d h)) y a' =
            F i' (applyTwo k (ofDiagram d h) y a)) ∧
          ∀ a, ∃ a' i', applyTwo k y (F i (ofDiagram d h)) a' =
            F i' (applyTwo k y (ofDiagram d h) a))

/-- An operation with two inputs applies to the kinds of two plane diagrams exactly when their
skeleta fit it. -/
theorem applies_iff {j : Op₂} {d e : Diagram Bool} (hd : IsDiagram d) (he : IsDiagram e) :
    Applies j (ofDiagram d hd).1 (ofDiagram e he).1 ↔
      Fits j (d.skeleton : Diagram Unit) (e.skeleton : Diagram Unit) := by
  refine ⟨fun h => ChordRel.fits_of_applies h ?_ ?_, applies_of_fits hd he⟩
  · show Quot.mk _ _ = skeletonOf d
    rw [skeletonOf, proper_eq hd.1, (isGraph_skeleton hd.1).skeleton_eq]
  · show Quot.mk _ _ = skeletonOf e
    rw [skeletonOf, proper_eq he.1, (isGraph_skeleton he.1).skeleton_eq]

/-- Changes of numbers that respect isotopy and keep the plane diagrams and the skeleta change names
only when the operations on diagrams do not see them. -/
theorem ChangesNames.of_diagrams {f : ℕ → Diagram Bool → Diagram Bool} {n : Diagram Bool → ℕ}
    {r : ℕ → Op₁ → Op₁} {s : ℕ → Op₂ → Op₂} {g : ℕ → Diagram Unit → Diagram Unit}
    (hf : ∀ i a b, Isotopic a b → Isotopic (f i a) (f i b)) (hff : ∀ i a, f i (f i a) = a)
    (hfd : ∀ i a, IsDiagram a → IsDiagram (f i a))
    (hg : ∀ i a b, SameSkeleton a b → SameSkeleton (g i a) (g i b))
    (hfg : ∀ i a, ((f i a).skeleton : Diagram Unit) = g i a.skeleton)
    (hr : ∀ i a, IsDiagram a → i + 1 < n a → ∀ j, ∃ i',
      gaussUnary (r i j) (f i a) = f i' (gaussUnary j a))
    (hs : ∀ i a b, IsDiagram a → IsDiagram b → i + 1 < n a → ∀ k,
      (Fits k (a.skeleton : Diagram Unit) (b.skeleton : Diagram Unit) →
        Fits (s i k) (g i a.skeleton) (b.skeleton : Diagram Unit)) ∧
      (Fits k (b.skeleton : Diagram Unit) (a.skeleton : Diagram Unit) →
        Fits k (b.skeleton : Diagram Unit) (g i a.skeleton)) ∧
      (∃ i', glue (s i k) (f i a) b = f i' (glue k a b)) ∧
        ∃ i', glue k b (f i a) = f i' (glue k b a)) : ChangesNames f n r s := by
  have hgen : ∀ i x, IsGen x → IsGen (Quot.map (f i) (hf i) x) := by
    rintro i _ ⟨a, ha, rfl⟩
    exact ⟨_, hfd i a ha, rfl⟩
  have hsk : ∀ i x, IsGen x →
      Class.skeleton (Quot.map (f i) (hf i) x) = Quot.map (g i) (hg i) (Class.skeleton x) := by
    rintro i _ ⟨a, ha, rfl⟩
    show skeletonOf (f i a) = Quot.map (g i) (hg i) (skeletonOf a)
    rw [skeletonOf, skeletonOf, proper_eq (hfd i a ha).1, proper_eq ha.1, hfg]
    rfl
  have hlong : ∀ x : SKTG.Class, IsGen x → IsLongSkeleton x.skeleton := by
    rintro _ ⟨a, ha, rfl⟩
    exact isLongSkeleton_skeletonOf ha
  let F : ℕ → (Σ β : sKTGSig.Kind, sKTG.Obj β) → Σ β : sKTGSig.Kind, sKTG.Obj β := fun i x =>
    ⟨⟨_, hlong _ (hgen i _ x.2.2.1)⟩, Quot.map (f i) (hf i) x.2.1, hgen i _ x.2.2.1, rfl⟩
  have hF : ∀ i a ha, F i (ofDiagram a ha) = ofDiagram (f i a) (hfd i a ha) := fun i a ha =>
    eq_of_class_eq rfl
  refine ⟨F, fun i x => ?_, fun i x y h => Subtype.ext ?_, fun i d hd =>
    ⟨⟨hfd i d hd, hF i d hd⟩, fun hi => ⟨fun j => ?_, fun k y => ?_⟩⟩⟩
  · obtain ⟨a, ha, rfl⟩ := obj_values.1 x
    exact eq_of_class_eq (congrArg (Quot.mk _) (hff i a))
  · exact (hsk i _ x.2.2.1).trans ((congrArg (Quot.map (g i) (hg i))
      (x.2.2.2.trans ((congrArg Subtype.val h).trans y.2.2.2.symm))).trans (hsk i _ y.2.2.1).symm)
  · obtain ⟨i', e⟩ := hr i d hd hi j
    exact ⟨i', eq_of_class_eq (congrArg (Quot.mk _) e)⟩
  · obtain ⟨b, hb, rfl⟩ := obj_values.1 y
    obtain ⟨h₁, h₂, ⟨i₁, e₁⟩, i₂, e₂⟩ := hs i d b hd hb hi k
    rw [hF]
    refine ⟨fun a => ⟨(applies_iff (hfd i d hd) hb).2 ?_, i₁, eq_of_class_eq ?_⟩,
      fun a => ⟨(applies_iff hb (hfd i d hd)).2 ?_, i₂, eq_of_class_eq ?_⟩⟩
    · exact hfg i d ▸ h₁ ((applies_iff hd hb).1 a)
    · show Class.binary (s i k) (Quot.mk _ (f i d)) (Quot.mk _ b) =
        Quot.map (f i₁) (hf i₁) (Class.binary k (Quot.mk _ d) (Quot.mk _ b))
      rw [Class.binary_mk k hd hb, Class.binary_mk _ (hfd i d hd) hb, e₁]
      rfl
    · exact hfg i d ▸ h₂ ((applies_iff hb hd).1 a)
    · show Class.binary k (Quot.mk _ b) (Quot.mk _ (f i d)) =
        Quot.map (f i₂) (hf i₂) (Class.binary k (Quot.mk _ b) (Quot.mk _ d))
      rw [Class.binary_mk k hb hd, Class.binary_mk _ hb (hfd i d hd), e₂]
      rfl

/-- An exchange of the numbers of two vertices respects the skeleta. -/
theorem sameSkeleton_exchangeVertices (i : ℕ) {a b : Diagram Unit} (h : SameSkeleton a b) :
    SameSkeleton (exchangeVertices i a) (exchangeVertices i b) := by
  unfold exchangeVertices
  rw [h.2.2.1]
  split_ifs with hi
  · have hg : IsAdjacentSwap a.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, hi, rfl⟩
    exact ⟨⟨h.1.1.renumber hg.involutive (fun k hk => hg.lt hk) (fun _ => rfl) fun _ => id, h.1.2⟩,
      h.2.1, congrArg (renumberTypes _) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1.map _,
      h.2.2.2.2.2.2⟩
  · exact h

/-- The numbers of the vertices and of the closed components only name edges and components: an
exchange of the numbers of two vertices, and one of the numbers of two closed components, changes
names only. -/
theorem exchange_changesNames :
    ChangesNames exchangeVertices (fun d => d.vertices.length)
      (fun i => Sum.map (Sum.map (exchangeEnd i) id) (exchangeEnd i))
      (fun i => Sum.map (Sum.map (exchangeEnd i) id)
        (Sum.map id (Prod.map (Sum.map (exchangeEnd i) id) id))) ∧
    ChangesNames exchangeLoops (fun d => d.loops.length)
      (fun i => Sum.map (exchangeEdge i) id) exchangeOp := by
  refine ⟨.of_diagrams (g := exchangeVertices) (fun i _ _ h => h.exchangeVertices i)
    exchangeVertices_exchangeVertices (fun i _ h => h.exchangeVertices i)
    (fun i _ _ h => sameSkeleton_exchangeVertices i h) (fun i a => ?_)
    (fun _ _ h hi => exists_gaussUnary_exchangeVertices h hi)
    fun i a b h h' hi k => ⟨fun hk => ?_, fun hk => ?_,
      exists_glue_exchangeVertices_left h.1.1 h'.1.1 hi k,
      exists_glue_exchangeVertices_right h'.1.1 h.1.1 i k⟩,
    .of_diagrams (g := exchangeLoops) (fun i _ _ h => h.exchangeLoops i)
      exchangeLoops_exchangeLoops (fun i _ h => h.exchangeLoops i)
      (fun i _ _ h => ?_) (fun i a => ?_)
      (fun _ _ _ hi j => exists_gaussUnary_exchangeLoops j hi)
      fun i a b h h' hi k => ⟨fun hk => ?_, fun hk => ?_, exists_glue_exchangeLoops_left k hi b,
        exists_glue_exchangeLoops_right k b i a⟩⟩
  · show (if i + 1 < a.vertices.length then _ else _ : Diagram Bool).skeleton =
      if i + 1 < a.vertices.length then _ else _
    split_ifs
    · refine congrArg (fun S => Diagram.mk _ _ _ S _ _) ?_
      show List.map _ (a.strands.map _) = (a.strands.map _).map _
      rw [List.map_map, List.map_map]
      rfl
    · rfl
  · have hg : IsAdjacentSwap a.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, hi, rfl⟩
    have := (ChordRel.fits_renumber hg.involutive (g₂ := id) (fun _ => rfl) k).2 hk
    rw [renumber_id] at this
    exact exchangeVertices_of_lt (d := (a.skeleton : Diagram Unit)) hi ▸ this
  · have hg : IsAdjacentSwap a.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, hi, rfl⟩
    have := (ChordRel.fits_renumber (g := id) (fun _ => rfl) hg.involutive k).2 hk
    have e : End.map id id id = id := funext fun ε => by rcases ε with i | ⟨v, l⟩ | c <;> rfl
    rw [renumber_id, e, Sum.map_id_id, Prod.map_id, Sum.map_id_id, Sum.map_id_id] at this
    exact exchangeVertices_of_lt (d := (a.skeleton : Diagram Unit)) hi ▸ this
  · refine ⟨⟨(same_exchangeLoops i _).valid h.1.1, h.1.2⟩, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
      h.2.2.2.2.2.1, ?_⟩
    have e := h.2.2.2.2.2.2
    rw [cycles_eq, cycles_eq] at e ⊢
    rw [loops_exchangeLoops, loops_exchangeLoops, map_exchange, map_exchange, e]
  · exact congrArg (fun L => Diagram.mk _ _ _ _ L _) (map_exchange _ i a.loops)
  · have hl : ∀ m < a.loops.length, exchangeName i m < a.loops.length := fun m hm => by
      unfold exchangeName
      split_ifs <;> omega
    rcases k with (ε | m) | u | ⟨ε | m, sg⟩
    · exact hk
    · exact ⟨by simpa [Diagram.skeleton] using hl m (by simpa [Diagram.skeleton] using hk.1), hk.2⟩
    · exact hk
    · exact hk
    · exact ⟨by simpa [Diagram.skeleton] using hl m (by simpa [Diagram.skeleton] using hk.1), hk.2⟩
  · rcases k with (ε | m) | u | ⟨ε | m, sg⟩ <;> exact hk

end SKTGStructureSanity

end WFoamB

namespace Supplements

namespace SignedGraphs

open WFoamB WFoamB.Diagram WFoamB.SKTG WFoamB.SKTGStructureSanity

/-- Graphs of one kind that differ: a strand with a kink of either sign and the bare strand are two
graphs of one skeleton. -/
theorem ofDiagram_kink_ne (s : Bool) (h : IsDiagram (kink [Mark.over 0, Mark.under 0] s)) :
    (ofDiagram _ h).1 = (ofDiagram strand (by decide)).1 ∧
      ofDiagram _ h ≠ ofDiagram strand (by decide) :=
  ⟨Subtype.ext (skeleton_values s).1, fun e => (class_ne s).1 (congrArg (fun x => x.2.1) e)⟩

/-! ### The operation symbols that the source does not have -/

/-- The source has the operation on the graph `g`: the switch of an edge or of a closed component
of `g`, or the unzip of an edge of `g` that is distinguished at both of its ends, which are
vertices of opposite signs; the two other edges point in where the edge starts, and out where it
stops. -/
def HasOperation (g : Diagram Unit) : Op₁ → Prop
  | Sum.inl (Sum.inl ε) => (g.strandAt ε).isSome
  | Sum.inl (Sum.inr k) => k < g.loops.length
  | Sum.inr ε => ∃ (v v' : ℕ) (w : List Mark),
      g.strandAt ε = some (End.leg v 0, w, End.leg v' 0) ∧ Unzippable v v' g

theorem isSome_strandAt_skeleton (d : Diagram Bool) (ε : End) :
    ((d.skeleton : Diagram Unit).strandAt ε).isSome ↔ (d.strandAt ε).isSome := by
  unfold Diagram.skeleton strandAt
  simp [List.find?_isSome]

/-- Where the source has no switch and no unzip, a plane diagram is returned as it is. -/
theorem gaussUnary_eq_self {d : Diagram Bool} (hd : IsDiagram d) {i : Op₁}
    (h : ¬ HasOperation d.skeleton i) : gaussUnary i d = d := by
  have hfrom : ∀ (ε : End) (v : ℕ), (∀ s ∈ d.strands, s.1 = End.leg v 0 → s.1 = ε ∨ s.2.2 = ε) →
      ¬ HasOperation d.skeleton (Sum.inr ε) → unzipFrom v d = d := fun ε v hε hn => by
    unfold unzipFrom
    split
    · rename_i a w v' l hs
      obtain ⟨hm, rfl⟩ := ArrowFlow.strandFrom_some hs
      have hε := hε _ hm rfl
      refine if_neg fun ⟨hl, hu⟩ => hn ⟨v, v', w.filter (· = Mark.wen), ?_,
        (unzippable_skeleton v v' d).2 hu⟩
      subst hl
      exact ArrowFlow.strandAt_eq_some (isGraph_skeleton hd.1).1
        (List.mem_map.2 ⟨_, hm, rfl⟩) hε
    · rfl
  rcases i with (ε | k) | ε
  · have hn : d.strandAt ε = none := Option.not_isSome_iff_eq_none.1 fun e =>
      h ((isSome_strandAt_skeleton d ε).2 e)
    simp only [gaussUnary, SKTG.switch, switchWith, hn]
  · have hn : d.loops[k]? = none := List.getElem?_eq_none <| not_lt.1 fun e => h <| by
      simpa [HasOperation, Diagram.skeleton] using e
    simp only [gaussUnary, switchLoop, hn]
  · show SKTG.unzip ε d = d
    unfold SKTG.unzip
    split
    · split_ifs with hl
      · subst hl
        split
        · exact hfrom _ _ (fun s _ e => Or.inl e) h
        · rename_i v _ v' l' _ _ _ hi
          split_ifs with hl'
          · subst hl'
            obtain ⟨hm, e⟩ := ArrowFlow.strandInto_some hi
            refine hfrom _ _ (fun s hs e' => Or.inr ?_) h
            obtain rfl := (ArrowFlow.sep2_of_valid hd.1).eq_of_start hs hm e'
            exact e
          · rfl
        · rfl
      · rfl
    · rfl

/-- The operation symbols that the source has: those with two inputs, and the switches and unzips
that the source has on the graph. -/
def IsSourceOp : sKTGSig.Op → Prop
  | Sum.inl i => ∃ g : Diagram Unit, IsGraph g ∧ Quot.mk _ g = i.2.1 ∧ HasOperation g i.1
  | Sum.inr _ => True

/-- A symbol that the source does not have is the identity: it keeps the kind and every graph. -/
theorem op_eq_self {i : Op₁ × SKTG.Kind} (h : ¬ IsSourceOp (Sum.inl i))
    (a : ∀ l : Fin (sKTGSig.dom (Sum.inl i)).length, sKTG.Obj ((sKTGSig.dom (Sum.inl i)).get l)) :
    sKTGSig.cod (Sum.inl i) = i.2 ∧ (sKTG.op (Sum.inl i) a).1 = (a ⟨0, Nat.zero_lt_one⟩).1 := by
  obtain ⟨i, β⟩ := i
  obtain ⟨d, hd, hx⟩ := (a ⟨0, Nat.zero_lt_one⟩).2.1
  have hs : skeletonOf d = β.1 := (congrArg Class.skeleton hx).trans (a ⟨0, Nat.zero_lt_one⟩).2.2
  have hn : gaussUnary i d = d := gaussUnary_eq_self hd fun ho => h
    ⟨d.skeleton, isGraph_skeleton hd.1, by rw [← hs, skeletonOf, proper_eq hd.1], ho⟩
  refine ⟨Subtype.ext ?_, ?_⟩
  · show SKTG.Skeleton.unary i β.1 = β.1
    rw [← hs, ← skeletonOf_gaussUnary i hd, hn]
  · show Class.unary i (a ⟨0, Nat.zero_lt_one⟩).1 = (a ⟨0, Nat.zero_lt_one⟩).1
    rw [← hx]
    exact congrArg (Quot.mk _) hn

/-- The signature with the operations of the source alone. -/
def sourceSig : AlgSignature :=
  AlgSignature.mk sKTGSig.Kind {β : sKTGSig.Op // IsSourceOp β} (fun β => sKTGSig.dom β.1)
    fun β => sKTGSig.cod β.1

/-- A structure with its other operations left out. -/
def onSource (A : AlgStructure sKTGSig) : AlgStructure sourceSig :=
  ⟨A.Obj, fun β => A.op β.1⟩

open AlgStructure in
theorem augPow_of_onSource {K : Type*} [CommRing K] {m : ℕ} {α : sourceSig.Kind}
    {f : (onSource sKTG).Obj α →₀ K} (h : AugPow (onSource sKTG) K m α f) :
    AugPow sKTG K m α f := by
  induction h with
  | zero m α => exact AugPow.zero (O := sKTG) m α
  | all α f => exact AugPow.all (O := sKTG) α f
  | aug α f h => exact AugPow.aug (O := sKTG) α f h
  | op β m f _ ih => exact AugPow.op (O := sKTG) β.1 m f ih
  | add m α f g _ _ ihf ihg => exact AugPow.add (O := sKTG) m α f g ihf ihg
  | smul m α c f _ ih => exact AugPow.smul (O := sKTG) m α c f ih
  | anti m α f _ ih => exact AugPow.anti (O := sKTG) m α f ih

/-- A symbol that is the identity changes no formal combination. -/
theorem opLin_eq_self {K : Type*} [CommRing K] {i : Op₁ × SKTG.Kind} (h : ¬ IsSourceOp (Sum.inl i))
    (f : ∀ l : Fin (sKTGSig.dom (Sum.inl i)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inl i)).get l) →₀ K)
    {P : ∀ α : sKTGSig.Kind, (sKTG.Obj α →₀ K) → Prop} (hP : P i.2 (f ⟨0, Nat.zero_lt_one⟩)) :
    P (sKTGSig.cod (Sum.inl i)) (sKTG.opLin K (Sum.inl i) f) := by
  classical
  have key : ∀ (t : sKTGSig.Kind) (φ : sKTG.Obj i.2 → sKTG.Obj t) (g : sKTG.Obj i.2 →₀ K),
      t = i.2 → (∀ x ∈ g.support, (φ x).1 = x.1) → P i.2 g →
        P t (∑ x ∈ g.support, Finsupp.single (φ x) (g x)) := by
    rintro _ φ g rfl hφ hg
    have e : ∑ x ∈ g.support, Finsupp.single (φ x) (g x) = g :=
      (Finset.sum_congr rfl fun x hx => by rw [Subtype.ext (hφ x hx)]).trans (Finsupp.sum_single g)
    exact e.symm ▸ hg
  let one (x : sKTG.Obj i.2) : ∀ l : Fin (sKTGSig.dom (Sum.inl i)).length,
      sKTG.Obj ((sKTGSig.dom (Sum.inl i)).get l) := fun l => match l with | ⟨0, _⟩ => x
  have e : sKTG.opLin K (Sum.inl i) f = ∑ x ∈ (f ⟨0, Nat.zero_lt_one⟩).support,
      Finsupp.single (sKTG.op (Sum.inl i) (one x)) (f ⟨0, Nat.zero_lt_one⟩ x) := by
    refine Finset.sum_bij' (fun a _ => a ⟨0, Nat.zero_lt_one⟩) (fun x _ => one x) ?_ ?_ ?_ ?_ ?_
    · exact fun a ha => Fintype.mem_piFinset.1 ha _
    · exact fun x hx => Fintype.mem_piFinset.2 fun l => match l with | ⟨0, _⟩ => hx
    · exact fun a _ => funext fun l => match l with | ⟨0, _⟩ => rfl
    · exact fun x _ => rfl
    · intro a _
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      exact congrArg₂ _ (congrArg _ (funext fun l => match l with | ⟨0, _⟩ => rfl))
        (Finset.prod_singleton _ _)
  obtain ⟨x⟩ := nonempty_obj i.2
  rw [e]
  exact key _ _ _ (op_eq_self h (one x)).1 (fun x _ => (op_eq_self h (one x)).2) hP

open AlgStructure in
/-- The powers of the augmentation ideal are those of the structure with the operations of the
source alone. -/
theorem augPow_onSource_iff {K : Type*} [CommRing K] {m : ℕ} {α : sKTGSig.Kind}
    {f : sKTG.Obj α →₀ K} : AugPow (onSource sKTG) K m α f ↔ AugPow sKTG K m α f := by
  refine ⟨augPow_of_onSource, fun h => ?_⟩
  induction h with
  | zero m α => exact AugPow.zero (O := onSource sKTG) m α
  | all α f => exact AugPow.all (O := onSource sKTG) α f
  | aug α f h => exact AugPow.aug (O := onSource sKTG) α f h
  | op β m f _ ih =>
    by_cases hβ : IsSourceOp β
    · exact AugPow.op (O := onSource sKTG) ⟨β, hβ⟩ m f ih
    · rcases β with i | j
      · rw [show ∑ l, m l = m ⟨0, Nat.zero_lt_one⟩ from Fin.sum_univ_one m]
        exact opLin_eq_self hβ f (P := fun α f => AugPow (onSource sKTG) K _ α f) (ih _)
      · exact absurd trivial hβ
  | add m α f g _ _ ihf ihg => exact AugPow.add (O := onSource sKTG) m α f g ihf ihg
  | smul m α c f _ ih => exact AugPow.smul (O := onSource sKTG) m α c f ih
  | anti m α f _ ih => exact AugPow.anti (O := onSource sKTG) m α f ih

/-- The maps that commute with the operations of the source commute with all operation symbols, when
the symbols that the source does not have are the identity in the target too. -/
theorem isHom_onSource_iff {A : AlgStructure sKTGSig}
    (hA : ∀ i, ¬ IsSourceOp (Sum.inl i) → ∀ a, A.op (Sum.inl i) a ≍ a ⟨0, Nat.zero_lt_one⟩)
    (Z : ∀ α : sKTGSig.Kind, sKTG.Obj α → A.Obj α) :
    AlgStructure.IsHom (onSource sKTG) (onSource A) Z ↔ AlgStructure.IsHom sKTG A Z := by
  refine ⟨fun h β a => ?_, fun h β a => h β.1 a⟩
  by_cases hβ : IsSourceOp β
  · exact h ⟨β, hβ⟩ a
  · rcases β with i | j
    · obtain ⟨hc, he⟩ := op_eq_self hβ a
      refine eq_of_heq (HEq.trans ?_ (hA i hβ _).symm)
      have key : ∀ (t : sKTGSig.Kind) (x : sKTG.Obj t) (y : sKTG.Obj i.2), t = i.2 → x.1 = y.1 →
          Z t x ≍ Z i.2 y := by
        rintro _ x y rfl hxy
        rw [Subtype.ext hxy]
      exact key _ _ _ hc he
    · exact absurd trivial hβ

/-! ### Kinds with other numbers -/

/-- The graph that an operation with one input makes of a knotted graph. -/
def unaryOp (j : Op₁) (x : Σ β : sKTGSig.Kind, sKTG.Obj β) : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ⟨_, sKTG.op (Sum.inl (j, x.1)) (single x.2)⟩

/-- The graph that an operation with two inputs makes of two knotted graphs that fit it. -/
def binaryOp (k : Op₂) (x y : Σ β : sKTGSig.Kind, sKTG.Obj β) (h : Applies k x.1 y.1) :
    Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ⟨_, sKTG.op (binOp k x y h) (pair x.2 y.2)⟩

/-- **Kinds that differ in their numbers are isomorphic**, for the changes `f i` of the numbers `i`
and `i + 1`, of which `n` counts those in a diagram: `E i` carries the graphs of every kind to those
of one kind, a graph to the graph of the changed diagram, and every operation at an edge to the
operation at the edge with its new name, `r i` or `s i`. -/
def IsRenaming (f : ℕ → Diagram Bool → Diagram Bool) (n : Diagram Bool → ℕ) (r : ℕ → Op₁ → Op₁)
    (s : ℕ → Op₂ → Op₂) (E : ℕ → Equiv.Perm (Σ β : sKTGSig.Kind, sKTG.Obj β)) : Prop :=
  (∀ i x y, x.1 = y.1 → (E i x).1 = (E i y).1) ∧
    ∀ i d (hd : IsDiagram d), (∃ hd', E i (ofDiagram d hd) = ofDiagram (f i d) hd') ∧
      (i + 1 < n d → ∀ x, x = ofDiagram d hd →
        (∀ j, ∃ i', unaryOp (r i j) (E i x) = E i' (unaryOp j x)) ∧
          ∀ k y, (∀ h : Applies k x.1 y.1, ∃ h' i',
              binaryOp (s i k) (E i x) y h' = E i' (binaryOp k x y h)) ∧
            ∀ h : Applies k y.1 x.1, ∃ h' i',
              binaryOp k y (E i x) h' = E i' (binaryOp k y x h))

/-- The signed knotted trivalent graph with a given class of diagrams. -/
def ofClass (x : SKTG.Class) (hx : IsGen x) : Σ β : sKTGSig.Kind, sKTG.Obj β :=
  ⟨⟨x.skeleton, by
    obtain ⟨d, hd, rfl⟩ := hx
    exact isLongSkeleton_skeletonOf hd⟩, x, hx, rfl⟩

/-- Changes of numbers that change names only, and that act on graphs without crossings, make kinds
isomorphic. -/
theorem exists_isRenaming {f : ℕ → Diagram Bool → Diagram Bool} {n : Diagram Bool → ℕ}
    {r : ℕ → Op₁ → Op₁} {s : ℕ → Op₂ → Op₂} (h : ChangesNames f n r s)
    (g : ℕ → Diagram Unit → Diagram Unit) (m : Diagram Unit → ℕ)
    (hg : ∀ i {a b}, SameSkeleton a b → SameSkeleton (g i a) (g i b))
    (hm : ∀ a b, SameSkeleton a b → m a = m b)
    (hfd : ∀ i d, IsDiagram d → IsDiagram (f i d))
    (hfg : ∀ i d, (f i d).skeleton = g i d.skeleton) (hnm : ∀ d, n d = m d.skeleton)
    (hl : ∀ i k a b, i + 1 < m a → Fits k a b → Fits (s i k) (g i a) b)
    (hr : ∀ i k a b, Fits k b a → Fits k b (g i a)) : ∃ E, IsRenaming f n r s E := by
  obtain ⟨F, hinv, hkind, hop⟩ := h
  refine ⟨fun i => (hinv i).toPerm _, hkind, fun i d hd => ⟨(hop i d hd).1, ?_⟩⟩
  rintro hi x rfl
  exact (hop i d hd).2 hi

/-- An edge has a new name when two vertices exchange their numbers. -/
theorem strandAt_exchange {σ : Type} (i : ℕ) (ε : End) {a : Diagram σ}
    (hi : i + 1 < a.vertices.length) (h : (a.strandAt ε).isSome) :
    ((exchangeVertices i a).strandAt (exchangeEnd i ε)).isSome := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h
  rw [exchangeVertices_of_lt hi]
  refine List.find?_isSome.2 ⟨_, List.mem_map_of_mem (List.mem_of_find?_eq_some ht), ?_⟩
  have := List.find?_some (p := fun s : Strand => s.1 = ε ∨ s.2.2 = ε) ht
  simp only [decide_eq_true_eq] at this ⊢
  exact this.imp (congrArg _) (congrArg _)

/-- The tangle ends keep their directions when two vertices exchange their numbers. -/
theorem isOut_exchange {σ : Type} (i : ℕ) (a : Diagram σ) (j : ℕ) :
    (exchangeVertices i a).isOut (End.tangle j) = a.isOut (End.tangle j) := by
  unfold exchangeVertices
  split_ifs
  · exact isOut_renumber (End.map_injective Function.injective_id (Equiv.injective _)
      Function.injective_id) (End.tangle j) a
  · rfl

/-- **The numbers of the vertices only name edges**: kinds that differ in the numbers of two
vertices are isomorphic. -/
theorem exists_isRenaming_vertices :
    ∃ E, IsRenaming exchangeVertices (fun d => d.vertices.length)
      (fun i => Sum.map (Sum.map (exchangeEnd i) id) (exchangeEnd i))
      (fun i => Sum.map (Sum.map (exchangeEnd i) id)
        (Sum.map id (Prod.map (Sum.map (exchangeEnd i) id) id))) E := by
  have hends : ∀ (i : ℕ) (a : Diagram Unit), (exchangeVertices i a).ends = a.ends ∧
      (exchangeVertices i a).loops = a.loops := fun i a => by
    unfold exchangeVertices
    split_ifs <;> exact ⟨rfl, rfl⟩
  have hins : ∀ (i : ℕ) (a : Diagram Unit), Insertable a → Insertable (exchangeVertices i a) :=
    fun i a h => ⟨(hends i a).1.trans h.1, by
      rw [isOut_exchange i, isOut_exchange i]
      exact h.2⟩
  refine exists_isRenaming exchange_changesNames.1 exchangeVertices (fun d => d.vertices.length)
    (fun i {a b} h => ?_) (fun a b h => by rw [h.2.2.1]) (fun i d h => h.exchangeVertices i)
    (fun i d => ?_) (fun d => rfl) (fun i k a b hi h => ?_) (fun i k a b h => ?_)
  · have hl : b.vertices.length = a.vertices.length := congrArg List.length h.2.2.1
    unfold exchangeVertices
    rw [hl]
    split_ifs with hi
    · have hg : IsAdjacentSwap a.vertices.length (Equiv.swap i (i + 1)) := Or.inr ⟨i, hi, rfl⟩
      exact ⟨⟨h.1.1.renumber hg.involutive (fun k hk => hg.lt hk) (fun _ => rfl) fun _ hk => hk,
        h.1.2⟩, h.2.1, congrArg (renumberTypes _) h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
        h.2.2.2.2.2.1.map _, h.2.2.2.2.2.2⟩
    · exact h
  · unfold exchangeVertices
    split_ifs with h h' h'
    · refine congrArg (fun L => Diagram.mk _ _ _ L _ _) ?_
      simp only [Diagram.renumber, mapEnds, setVertices, setStrands, Diagram.skeleton, strands_mk,
        List.map_map]
      rfl
    · exact absurd h h'
    · exact absurd h' h
    · rfl
  · rcases k with (ε | k) | u | ⟨ε | k, sg⟩
    · exact ⟨strandAt_exchange i ε hi h.1, h.2⟩
    · exact ⟨(hends i a).2 ▸ h.1, h.2⟩
    · exact ⟨(hends i a).1.trans h.1, h.2⟩
    · exact ⟨strandAt_exchange i ε hi h.1, h.2⟩
    · exact ⟨(hends i a).2 ▸ h.1, h.2⟩
  · rcases k with (ε | k) | u | ⟨ε | k, sg⟩
    · exact ⟨h.1, hins i a h.2⟩
    · exact ⟨h.1, hins i a h.2⟩
    · exact ⟨h.1, (hends i a).1.trans h.2⟩
    · exact ⟨h.1, (hends i a).1.trans h.2⟩
    · exact ⟨h.1, (hends i a).1.trans h.2⟩

/-- **The numbers of the closed components only name them**: kinds that differ in the numbers of two
closed components are isomorphic. -/
theorem exists_isRenaming_loops :
    ∃ E, IsRenaming exchangeLoops (fun d => d.loops.length)
      (fun i => Sum.map (exchangeEdge i) id) exchangeOp E := by
  have hname : ∀ {i k n : ℕ}, i + 1 < n → k < n → exchangeName i k < n := fun hi hk => by
    unfold exchangeName
    split_ifs <;> omega
  have hlen : ∀ (i : ℕ) (a : Diagram Unit), (exchangeLoops i a).loops.length = a.loops.length :=
    fun i a => length_exchange i a.loops
  refine exists_isRenaming exchange_changesNames.2 exchangeLoops (fun d => d.loops.length)
    (fun i {a b} h => ?_) (fun a b h => ?_) (fun i d h => h.exchangeLoops i)
    (fun i d => ?_) (fun d => ?_) (fun i k a b hi h => ?_) (fun i k a b h => by
      rcases k with (ε | k) | u | ⟨ε | k, sg⟩ <;> exact h)
  · refine ⟨⟨⟨h.1.1.1, ((marks_exchangeLoops i a).filter _).trans h.1.1.2⟩, h.1.2⟩, h.2.1, h.2.2.1,
      h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, ?_⟩
    have h6 := h.2.2.2.2.2.2
    rw [cycles_eq, cycles_eq] at h6 ⊢
    rw [loops_exchangeLoops, loops_exchangeLoops, map_exchange, map_exchange, h6]
  · simpa using (congrArg List.length h.2.2.2.2.2.2).symm
  · exact congrArg (fun L => Diagram.mk _ _ _ _ L _) (map_exchange _ i d.loops)
  · exact (List.length_map _).symm
  · rcases k with (ε | k) | u | ⟨ε | k, sg⟩
    exacts [h, ⟨(hlen i a).symm ▸ hname hi h.1, h.2⟩, h, h, ⟨(hlen i a).symm ▸ hname hi h.1, h.2⟩]

/-- **Closed components are needed**: a strand that runs twice around a loop, along one edge, is a
graph without closed components; the unzip of that edge splits off a circle. -/
theorem unaryOp_unzip_circle :
    ∃ (h : IsDiagram (Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 1),
        (End.leg 0 0, [], End.leg 1 0), (End.leg 1 1, [], End.leg 0 2),
        (End.leg 1 2, [], End.tangle 1)] [] []))
      (h' : IsDiagram (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [[]] [])),
      unaryOp (Sum.inr (End.leg 0 0)) (ofDiagram _ h) = ofDiagram _ h' :=
  ⟨by decide, by decide, eq_of_class_eq (Quot.sound (Relation.EqvGen.rel _ _ (by decide)))⟩

end SignedGraphs

end Supplements
