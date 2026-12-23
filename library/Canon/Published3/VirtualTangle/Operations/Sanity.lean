/-
Tests for the operations on virtual tangle diagrams.
-/
import Canon.Lemmas.Links3.VirtualTangle.PlaneSum
import Canon.Published3.VirtualTangle.Operations
import Canon.Published3.VirtualTangle.Wire

/-!
# Tests for the operations on virtual tangle diagrams

* Examples of diagrams side by side, with the ends of the first one first.
* Joining the ends of a strand gives a circle, joining two ends of a crossing a curl.
* A quarter turn exchanges the tangles `0` and `∞` and turns a positive crossing into a negative
  one; it is counterclockwise, and four of them are no turn.
* The sum of two virtual crossings is the tangle `0`, and `∞ + ∞` is `∞` with a circle.  For
  tangle diagrams in the plane the sum is the official sum `Diagram.tangleSum`.
* In examples the operations are those of the circuit algebra for simple wiring diagrams.
-/

namespace Published3.VirtualTangleDiagram.OperationsSanity

open BarNatan BarNatan.TangleDiagram

/-- A single strand. -/
def strand : VirtualTangleDiagram 2 :=
  ⟨0, tableArcs 2 0 ![1, 0] (by decide) (by decide), Fin.elim0⟩

/-- A crossing, whose darts are joined to the four ends in their order. -/
def crossing : VirtualTangleDiagram 4 := ⟨1, ArcDiagram.radial 4, fun _ => true⟩

/-- The virtual crossing: two strands that pass each other, without a crossing. -/
def virtualCrossing : VirtualTangleDiagram 4 :=
  ⟨0, tableArcs 4 0 ![2, 3, 0, 1] (by decide) (by decide), Fin.elim0⟩

/-- The tangle `∞` with `l` circles. -/
def inftyCircles (l : ℕ) : VirtualTangleDiagram 4 :=
  ⟨0, { tableArcs 4 0 ![3, 2, 1, 0] (by decide) (by decide) with loops := l }, Fin.elim0⟩

/-- A strand with a curl between the ends `0` and `1`, and one without crossings between the ends
`2` and `3`. -/
def curlFirst : VirtualTangleDiagram 4 :=
  ⟨1, tableArcs 4 1 ![4, 5, 3, 2, 0, 1, 7, 6] (by decide) (by decide), fun _ => true⟩

/-- A strand without crossings between the ends `0` and `3`, and one with a curl between the ends
`1` and `2`. -/
def curlRight : VirtualTangleDiagram 4 :=
  ⟨1, tableArcs 4 1 ![3, 4, 5, 0, 1, 2, 7, 6] (by decide) (by decide), fun _ => true⟩

/-! ### Juxtaposition -/

/-- Two strands side by side are the tangle `0`, with its ends in the order of the strands. -/
theorem isIso_juxtapose_strand : IsIso (strand.juxtapose strand) zeroTangle := by decide +kernel

/-- A strand and a crossing side by side: the first two ends belong to the strand and the other
four to the crossing.  In the other order they do not. -/
theorem isIso_juxtapose_crossing :
    IsIso (strand.juxtapose crossing)
      ⟨1, tableArcs 6 1 ![1, 0, 6, 7, 8, 9, 2, 3, 4, 5] (by decide) (by decide), fun _ => true⟩ ∧
    ¬ IsIso (strand.juxtapose crossing) (crossing.juxtapose strand) := by
  decide +kernel

/-- Circles add up when diagrams are put side by side. -/
theorem loops_juxtapose : ((inftyCircles 2).juxtapose (inftyCircles 3)).arcs.loops = 5 := rfl

/-! ### Joining the last ends -/

/-- Joining the ends of a strand gives a circle, joining those of the second one of two strands a
strand and a circle. -/
theorem joinLastEnds_strand : strand.joinLastEnds.arcs.loops = 1 ∧
    IsIso zeroTangle.joinLastEnds (strand.juxtapose strand.joinLastEnds) := by
  decide +kernel

/-- Joining the last two ends of a virtual crossing gives a strand without crossings, and joining
those of a crossing gives a strand with a curl. -/
theorem joinLastEnds_crossing : IsIso virtualCrossing.joinLastEnds strand ∧
    IsIso crossing.joinLastEnds
      ⟨1, tableArcs 2 1 ![2, 3, 0, 1, 5, 4] (by decide) (by decide), fun _ => true⟩ := by
  decide +kernel

/-! ### The quarter turn -/

/-- A quarter turn exchanges the tangles `0` and `∞`. -/
theorem isIso_quarterTurn_zero : IsIso (quarterTurn zeroTangle) inftyTangle ∧
    IsIso (quarterTurn inftyTangle) zeroTangle := by
  decide +kernel

/-- A quarter turn makes a negative crossing out of a positive one. -/
theorem isIso_quarterTurn_one : IsIso (quarterTurn (integerTangle 1)) (integerTangle (-1)) ∧
    ¬ IsIso (quarterTurn (integerTangle 1)) (integerTangle 1) := by
  decide +kernel

/-- The turn is counterclockwise: it carries a curl at the bottom to the right. -/
theorem isIso_quarterTurn_curl : IsIso (quarterTurn curlFirst) curlRight ∧
    ¬ IsIso (quarterTurn.symm curlFirst) curlRight := by
  decide +kernel

/-- Four quarter turns are no turn. -/
theorem quarterTurn_four (D : VirtualTangleDiagram 4) :
    quarterTurn (quarterTurn (quarterTurn (quarterTurn D))) = D := by
  refine congrArg₂ (VirtualTangleDiagram.mk D.numCrossings) (ArcDiagram.ext (fun x => ?_) rfl) rfl
  have h : ∀ y : ArcEnd (Fin D.numCrossings) (fun _ => 4) 4, Sum.map (finRotate 4) id
      (Sum.map (finRotate 4) id (Sum.map (finRotate 4) id (Sum.map (finRotate 4) id y))) = y := by
    rintro (i | y)
    · fin_cases i <;> rfl
    · rfl
  have h' : ∀ y : ArcEnd (Fin D.numCrossings) (fun _ => 4) 4, Sum.map (finRotate 4).symm id
      (Sum.map (finRotate 4).symm id (Sum.map (finRotate 4).symm id
        (Sum.map (finRotate 4).symm id y))) = y := by
    rintro (i | y)
    · fin_cases i <;> rfl
    · rfl
  exact (h _).trans (congrArg D.arcs.pair (h' x))

/-! ### The sum -/

/-- Two virtual crossings cancel in a sum. -/
theorem isIso_virtualCrossing_sum : IsIso (virtualCrossing.sum virtualCrossing) zeroTangle := by
  decide +kernel

/-- The inner arcs of `∞ + ∞` close up to a circle. -/
theorem isIso_infty_sum : IsIso (inftyTangle.sum inftyTangle) (inftyCircles 1) := by
  decide +kernel

/-- The second summand is on the right: in `1 + ∞` the right ends are joined by an arc without
crossings, in `∞ + 1` they are not. -/
theorem sum_order : ((integerTangle 1).sum inftyTangle).arcs.pair (Sum.inl 1) = Sum.inl 2 ∧
    (inftyTangle.sum (integerTangle 1)).arcs.pair (Sum.inl 1) ≠ Sum.inl 2 := by
  decide +kernel

/-- For plane tangle diagrams the sum is their sum in the plane. -/
theorem sum_ofPlane (S T : TangleB.PD 2 2) :
    sum (ofPlane S) (ofPlane T) = ofPlane (Diagram.tangleSum S T) :=
  (Links.ofPlane_tangleSum S T).symm

/-! ### The circuit algebra -/

/-- The wiring diagram with two inputs side by side, each with four points, whose wires lead to the
output. -/
def sideArcs : ArcDiagram (Fin 2) (fun _ => 4) 8 where
  pair := Sum.elim (fun q => Sum.inr (![⟨0, 0⟩, ⟨0, 1⟩, ⟨0, 2⟩, ⟨0, 3⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨1, 2⟩,
    ⟨1, 3⟩] q)) fun x => Sum.inl (![![0, 1, 2, 3], ![4, 5, 6, 7]] x.1 x.2)
  loops := 0

/-- The wiring diagram with one input of four points, the last two of which are joined. -/
def joinArcs : ArcDiagram (Fin 1) (fun _ => 4) 2 where
  pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨0, 1⟩]
    fun x => ![Sum.inl 0, Sum.inl 1, Sum.inr ⟨0, 3⟩, Sum.inr ⟨0, 2⟩] x.2
  loops := 0

/-- The wiring diagram with two inputs, the second to the right of the first, whose inner corners
are joined. -/
def sumArcs : ArcDiagram (Fin 2) (fun _ => 4) 4 where
  pair := Sum.elim ![Sum.inr ⟨0, 0⟩, Sum.inr ⟨1, 1⟩, Sum.inr ⟨1, 2⟩, Sum.inr ⟨0, 3⟩]
    fun x => ![![Sum.inl 0, Sum.inr ⟨1, 0⟩, Sum.inr ⟨1, 3⟩, Sum.inl 3],
      ![Sum.inr ⟨0, 1⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨0, 2⟩]] x.1 x.2
  loops := 0

/-- Joining the last two ends is an operation of the circuit algebra. -/
theorem isIso_wire_joinArcs : ∀ D ∈ [crossing, virtualCrossing, zeroTangle, inftyTangle],
    IsIso (wire joinArcs fun _ => D) D.joinLastEnds := by
  decide +kernel

/-- Juxtaposition is an operation of the circuit algebra. -/
theorem isIso_wire_sideArcs :
    IsIso (wire sideArcs ![crossing, virtualCrossing]) (crossing.juxtapose virtualCrossing) := by
  decide +kernel

/-- The sum is an operation of the circuit algebra. -/
theorem isIso_wire_sumArcs : ∀ D ∈ [crossing, inftyTangle], ∀ E ∈ [crossing, inftyTangle],
    IsIso (wire sumArcs ![D, E]) (D.sum E) := by
  decide +kernel

end Published3.VirtualTangleDiagram.OperationsSanity
