/-
The R-matrix state sum of the coloured Jones polynomial of a downward link diagram.
-/
import Canon.Diagram.Isthmus
import Canon.Published3.ColouredJones.CrossingWeight

/-!
# The state sum of the coloured Jones polynomial

In a downward link diagram both strands run downwards at every crossing.  The coloured Jones
polynomial of colour `n` is the sum over the labellings of its arcs by the numbers `0, …, n`, the
states, of a product of local weights: one for each crossing, built from `q`-Pochhammer symbols and
`q`-binomial coefficients, and a power of `q` for each local maximum and minimum.

The local maxima and minima on an arc enter only through the number of full turns that the arc
makes between its two crossings, at both of which it runs downwards.  So a downward diagram is given
by the code of the diagram, an orientation and these numbers of turns.

## Main definitions

* `Published3.DownwardDiagram`: a downward link diagram.
* `Published3.DownwardDiagram.stateSum`: the state sum.
-/

namespace Published3

open Diagram

/-- Twice the number of full turns, counterclockwise, that are made along the boundary of the region
whose boundary walk passes through `d`, when this boundary is run through with the region on the
left and both strands at every crossing run downwards.  The walk
`Diagram.PD.nextCorner` has the region on the right, so that the turns of its arcs are
subtracted.  Between two strands that both leave or both arrive, which is below or above the
crossing, the boundary makes half a turn; it makes none at the sides of the crossing. -/
def regionTurns (D : PD) (o : D.Orientation) (turns : D.Dart → ℤ) (d : D.Dart) : ℤ :=
  ∑ e with D.nextCorner.SameCycle d e,
    ((if o.out (D.edge e) = o.out (D.nextCorner e) then 1 else 0) - 2 * turns e)

/-- A **downward link diagram**: an oriented link diagram in the plane, in general position for the
height, whose strands run downwards at every crossing. It is given by the code of the diagram, an
orientation, and for every dart `d` the number `turns d` of full turns that the direction of the arc
makes, counterclockwise, on the way from the crossing of `d` to the crossing at the other end; this
is the sum of `1 / 2` for every local maximum or minimum that turns counterclockwise and `-1 / 2`
for every other one. From the other end the turns have the opposite sign. That the diagram is drawn
in the plane means that the boundary of every region makes one full turn: counterclockwise for a
bounded region and clockwise for an unbounded one, when it is run through with the region on the
left.

See more: garoufalidis-le-nahm-sums p.11
See more: garoufalidis-le-nahm-sums p.12
Convention: the local maxima and minima on an arc are recorded by their sum of winding numbers only; the pieces of a diagram that is not connected have an unbounded region each. -/
structure DownwardDiagram where
  /-- The code of the diagram. -/
  toPD : PD
  /-- The orientation, which is downward at the crossings. -/
  orientation : toPD.Orientation
  /-- The number of full turns of the arc that starts at a dart. -/
  turns : toPD.Dart → ℤ
  turns_edge : ∀ d, turns (toPD.edge d) = -turns d
  regionTurns_eq : ∀ d, regionTurns toPD orientation turns d = 2 ∨
    regionTurns toPD orientation turns d = -2

namespace DownwardDiagram

variable (X : DownwardDiagram)

/-- The arcs between the crossings of a downward diagram, each given by the dart at which it leaves
a crossing. -/
abbrev Arc : Type := {d : X.toPD.Dart // X.orientation.out d = true}

/-- The arc that leaves or arrives at a dart. -/
def arc (d : X.toPD.Dart) : X.Arc :=
  if h : X.orientation.out d = true then ⟨d, h⟩
  else ⟨X.toPD.edge d, by rw [X.orientation.out_edge, Bool.eq_false_iff.2 h]; rfl⟩

/-- The dart at which the over strand of the crossing `c` arrives, for `b = true`, or the under
strand, for `b = false`. -/
def arrival (b : Bool) (c : X.toPD.Crossing) : X.toPD.Dart :=
  let d : X.toPD.Dart := (c, if X.toPD.isOver (c, 0) = b then 0 else 1)
  if X.orientation.out d = true then X.toPD.opp d else d

/-- The label, in the state `r`, of the arc on which a strand arrives at the crossing `c`: the over
strand for `b = true`, the under strand for `b = false`. -/
def labelIn {n : ℕ} (r : X.Arc → Fin (n + 1)) (b : Bool) (c : X.toPD.Crossing) : ℕ :=
  r (X.arc (X.arrival b c))

/-- The label, in the state `r`, of the arc on which a strand leaves the crossing `c`: the over
strand for `b = true`, the under strand for `b = false`. -/
def labelOut {n : ℕ} (r : X.Arc → Fin (n + 1)) (b : Bool) (c : X.toPD.Crossing) : ℕ :=
  r (X.arc (X.toPD.opp (X.arrival b c)))

variable {R : Type*} [CommRing R] (v : Rˣ)

/-- The weight of the crossing `c` in the state `r` of colour `n`, at a square root `v` of `q`. The
over strand runs from the upper right to the lower left at a positive crossing and from the upper
left to the lower right at a negative one. -/
def weight {n : ℕ} (r : X.Arc → Fin (n + 1)) (c : X.toPD.Crossing) : R :=
  if X.toPD.sign X.orientation c = 1 then
    ColouredJones.crossingWeight v n true (X.labelOut r true c) (X.labelOut r false c)
      (X.labelIn r false c) (X.labelIn r true c)
  else
    ColouredJones.crossingWeight v n false (X.labelOut r false c) (X.labelOut r true c)
      (X.labelIn r true c) (X.labelIn r false c)

/-- The **state sum of the coloured Jones polynomial** `J_n` of a downward link diagram whose
components are all coloured by the representation of `sl₂` of dimension `n + 1`, at a square root
`v` of `q`. It is the sum over the states `r`, which label the arcs by `0, …, n`, of the product of
the weights of the crossings, which vanish unless the state is admissible, and of the factors
`q ^ (w (2 a - n) / 2)` for the arcs of label `a` that make `w` full turns. A component without
crossings is a circle with a label `a` of its own and gives the factor
`∑ a ≤ n, q ^ ((2 a - n) / 2)`, whichever way it turns.

See more: garoufalidis-le-nahm-sums p.13
Convention: `v` stands for `q ^ (1 / 2)` and may be a unit of any commutative ring; the value on the unknot is `[n + 1]`, and the framing does not matter. -/
def stateSum (n : ℕ) : R :=
  (∑ a ∈ Finset.range (n + 1), ((v ^ (2 * (a : ℤ) - n) : Rˣ) : R)) ^ X.toPD.loops *
    ∑ r : X.Arc → Fin (n + 1), (∏ c, X.weight v r c) *
      ∏ d : X.Arc, ((v ^ (X.turns d.1 * (2 * ((r d : ℕ) : ℤ) - n)) : Rˣ) : R)

end DownwardDiagram

end Published3
