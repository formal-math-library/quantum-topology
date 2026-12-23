/-
State sums of links coloured by modules of quantum `sl₂`.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Lee.Pattern
import Canon.Published3.ColoredJones.DownwardStateSum
import Canon.Published3.QuantumSl2.ColouredCrossing
import Canon.Published3.StateSum.VertexModel

/-!
# State sums of links coloured by modules of quantum `sl₂`

The quantum group `U_q(sl₂)` gives an invariant of framed oriented links whose components are
coloured by weight modules.  It is computed by a vertex model on a downward diagram of the link: an
edge is labelled by a basis vector of the module of its component, a crossing has the weight given
by the R-matrix, and an edge that turns has a weight given by the element `K`.  For the irreducible
modules this is the coloured Jones polynomial.

## Main definitions

* `Published3.QuantumSl2.linkStateWeight`: the weight of one labelling.
* `Published3.QuantumSl2.linkStateSum`: the sum of the weights of all labellings.
-/

open Diagram

namespace Published3

namespace DownwardDiagram

variable (X : DownwardDiagram)

/-- The orientation of a downward diagram against its strands: with it both strands run upwards at
every crossing. -/
def upward : X.toPD.Orientation where
  out d := !X.orientation.out d
  out_edge d := congrArg _ (X.orientation.out_edge d)
  out_opp d := congrArg _ (X.orientation.out_opp d)
  loopDir i := !X.orientation.loopDir i

/-- The number of full turns, counterclockwise, that an edge of a downward diagram makes in the
direction of its strand.  A component without crossings is a circle, which makes one turn. -/
def edgeTurns : X.toPD.Edge → ℤ :=
  Sum.elim
    (Quotient.lift (fun d => if X.orientation.out d then X.turns d else -X.turns d) fun d _ h => by
      rcases h with rfl | rfl
      · rfl
      · rw [X.orientation.out_edge, X.turns_edge]
        cases X.orientation.out d <;> simp)
    fun i => if X.orientation.loopDir i then 1 else -1

end DownwardDiagram

namespace QuantumSl2

open _root_.QuantumSl2 WeightModuleB

universe u

variable {k : Type u} [Field k] {s : kˣ} {D : PD}

/-- The dart at the lower left of the crossing `c` of an oriented diagram, when the crossing is
turned so that both strands run upwards: a strand arrives there, and the other one arrives at the
next dart counterclockwise. -/
def lowerLeft (o : D.Orientation) (c : D.Crossing) : ZMod 4 :=
  if o.out (c, 0) then (if o.out (c, 1) then 2 else 1) else (if o.out (c, 1) then 3 else 0)

/-- The weight of the crossing `c` of an oriented diagram whose components are coloured by weight
modules, for the labels `ℓ` at its four darts.  The crossing is turned so that both strands run
upwards; if `x` and `y` are their colours, from left to right at the lower ends, the weight is an
entry of the matrix of the map `x ⊗ y → y ⊗ x` that is assigned to the crossing. -/
noncomputable def crossingEntry (o : D.Orientation) (X : D.Component → WeightModuleB (s ^ 2))
    (c : D.Crossing) (ℓ : ∀ i : ZMod 4, (X (D.componentOf (c, i))).ι) : k :=
  let i := lowerLeft o c
  let x := X (D.componentOf (c, i))
  let y := X (D.componentOf (c, i + 1))
  let upperRight : x.ι := cast (congrArg (fun z => (X z).ι) (D.componentOf_opp (c, i))) (ℓ (i + 2))
  let upperLeft : y.ι :=
    cast (congrArg (fun z => (X z).ι) (D.componentOf_opp (c, i + 1))) (ℓ (i + 1 + 2))
  colouredCrossing (D.sign o c = 1) x y (upperLeft, upperRight) (ℓ i, ℓ (i + 1))

variable (X : DownwardDiagram) (V : X.toPD.Component → WeightModuleB (s ^ 2))

/-- The weight of the labelling `ℓ` in the state sum of a downward link diagram `X` whose components
are coloured by weight modules of the quantum group `U_q(sl₂)`, `q = s²`.  The edges are labelled by
vectors of the weight bases of the modules of their components.  A crossing gives the entry, for the
labels of its ends, of the map from the tensor product of the modules at the two lower ends to that
at the two upper ends: the R-matrix followed by the flip at a positive crossing, and the inverse of
such a map at a negative one.  An edge that makes `t` full turns counterclockwise and has a label of
weight `w` gives the factor `q ^ (t w)`, by which `K ^ t` acts on the label.

See more: garoufalidis-le-nahm-sums p.42
See more: garoufalidis-le-nahm-sums p.13
See more: garoufalidis-le-q-holonomic p.12
Convention: `q = s²` stands for the square root `v` of the `q` of the source. -/
noncomputable def linkStateWeight (ℓ : ∀ e, (V (X.toPD.edgeComponent e)).ι) : k :=
  vertexStateWeight X.toPD (S := fun e => (V (X.toPD.edgeComponent e)).ι)
    (crossingEntry X.upward V)
    (fun e a => (((s ^ 2) ^ (X.edgeTurns e * (V (X.toPD.edgeComponent e)).wt a) : kˣ) : k)) ℓ

/-- The state sum of a downward link diagram `X` whose components are coloured by weight modules of
the quantum group `U_q(sl₂)`, `q = s²`: the sum of the weights of all labellings of the edges by
vectors of the weight bases.  It is the invariant of the framed oriented link with the framing of
the diagram.  If all the modules are irreducible, it is the coloured Jones polynomial, whose value
on a circle coloured by the module of dimension `n + 1` is the quantum integer `[n + 1]`.

See more: garoufalidis-le-nahm-sums p.42
See more: garoufalidis-le-nahm-sums p.13
See more: garoufalidis-le-q-holonomic p.12
Convention: `q = s²` stands for the square root `v` of the `q` of the source. -/
noncomputable def linkStateSum : k :=
  ∑ ℓ : ∀ e, (V (X.toPD.edgeComponent e)).ι, linkStateWeight X V ℓ

end QuantumSl2

end Published3
