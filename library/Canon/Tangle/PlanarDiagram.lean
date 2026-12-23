/-
Combinatorial tangle diagrams: crossings with four cyclically ordered ends, end points on the
bottom and top lines, arcs drawn in the strip, over/under data.
-/
import Canon.Diagram.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Combinatorial tangle diagrams

A plane diagram of a tangle in the strip `ℝ × [0, 1]` is recorded, up to isotopy of diagrams, by
its combinatorial structure: the crossings, the four ends of strands at each crossing in their
counterclockwise order, the end points on the bottom and on the top line, the arcs that join all
these, the choice of the strand in front at each crossing, and the number of closed components
that meet no crossing.  This is the code `Diagram.PD` of a link diagram with end points added.
As there, the record is that of a diagram in the plane: the arcs can be drawn in the strip, with
these cyclic orders at the crossings and with the end points in their order on the two lines.
A code without end points is the code of a link diagram.

## Main definitions

* `TangleB.PD.IsPlanar`: the pairings of the ends at the crossings and of the end points that can
  be drawn in the strip.
* `TangleB.PD a b`: the code of a plane tangle diagram with `a` end points on the bottom line
  and `b` end points on the top line.
* `TangleB.PD.Orientation`: a direction on every component of a diagram.
-/

namespace TangleB

namespace PD

variable {a b : ℕ}

/-- The place of an end point on the boundary of the strip, read counterclockwise from the bottom
left corner: the end points of the bottom line from left to right, then those of the top line
from right to left. -/
def boundaryEquiv (a b : ℕ) : Fin a ⊕ Fin b ≃ Fin (a + b) :=
  (Equiv.sumCongr (Equiv.refl (Fin a)) Fin.revPerm).trans finSumFinEquiv

/-- The turn to the next dart counterclockwise about a vertex, for a diagram with `n` crossings,
`a` bottom and `b` top end points drawn on the sphere.  The darts are the four ends of strands at
each crossing and the end points.  The vertices are the crossings and, if the diagram has end
points, one more vertex, to which the region outside the strip is contracted; the darts at this
vertex are the end points, which follow each other about it in their clockwise order on the
boundary of the strip. -/
def rotPerm (n a b : ℕ) : Equiv.Perm ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :=
  Equiv.sumCongr (Equiv.prodCongr (Equiv.refl (Fin n)) (finRotate 4))
    ((boundaryEquiv a b).trans ((finRotate (a + b)).symm.trans (boundaryEquiv a b).symm))

/-- The darts that are reached from a set `S` of darts in at most one step, along an arc of the
pairing `edge` or to the next dart about a vertex. -/
def reachStep {n : ℕ}
    (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))
    (S : Finset ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))) :
    Finset ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :=
  S ∪ (S.image (rotPerm n a b) ∪ S.image edge)

/-- The number of connected pieces of the diagram with the arcs `edge` drawn on the sphere, the
region outside the strip being contracted to a vertex.  The piece of a dart `d` is found by
starting from `d` and taking as many steps as there are darts. -/
def numPieces {n : ℕ}
    (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) : ℕ :=
  (Finset.univ.image fun d =>
    (reachStep edge)^[Fintype.card ((Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b))] {d}).card

/-- The arcs `edge` pair the ends of strands at `n` crossings and the `a` bottom and `b` top end
points as in a diagram drawn in the strip, with the four ends at each crossing in their
counterclockwise order and the end points on the bottom and top lines in their order.  This is
stated by Euler's formula `V + F = E + 2 C` for the diagram drawn on the sphere, the region
outside the strip being contracted to one more vertex: `V` is the number of vertices, `F` the
number of faces, which are the cycles of the permutation that follows an arc and then turns to
the next dart counterclockwise, `E` the number of arcs and `C` the number of connected pieces.
The strand in front at the crossings and the closed components without crossings play no role.
By the genus inequality the formula can hold only if no dart is its own partner, so that every
arc has two ends.

See more: hass-lagarias-pippenger-complexity p.8
See more: khovanov-functor-valued-tangles p.27
Convention: planarity is Euler's formula on the sphere, the outside of the strip counting as one vertex about which the end points follow each other in their order on the boundary; closed components without crossings are left aside.
-/
def IsPlanar {n : ℕ}
    (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) : Prop :=
  ∃ h : ∀ d, edge (edge d) = d,
    Diagram.numCycles (rotPerm n a b) +
        Diagram.numCycles (rotPerm n a b * Function.Involutive.toPerm edge h) =
      Diagram.numCycles (Function.Involutive.toPerm edge h) + 2 * numPieces edge

instance {n : ℕ}
    (edge : (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) → (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b)) :
    Decidable (IsPlanar edge) :=
  inferInstanceAs (Decidable (∃ _ : ∀ d, edge (edge d) = d, _))

end PD

/-- A plane diagram of a tangle with `a` end points on the bottom line, `b` end points on the top
line and `numCrossings` crossings, in combinatorial terms: the combinatorial structure of the
diagram, which an isotopy of plane diagrams does not change.

The darts are the four ends `(c, 0)`, …, `(c, 3)` of strands at each crossing `c`, listed
counterclockwise, with `(c, 0)`, `(c, 2)` on one strand and `(c, 1)`, `(c, 3)` on the other, and
the end points, numbered from the left: `Sum.inl i` on the bottom line, `Sum.inr j` on the top
line.  The map `edge` exchanges the two darts joined by an arc, `oddOver c` tells whether the
strand through `(c, 1)` and `(c, 3)` is in front, and `loops` counts the closed components without
crossings.  Finally `planar` says that the arcs are drawn in the strip without meeting each
other, with these cyclic orders at the crossings and with the end points in their order on the
two lines (`TangleB.PD.IsPlanar`).

`TangleB.PD.Presents` ties a code to a tangle in space.  A code without end points is a link
diagram code, `Diagram.PD`.

See more: khovanov-functor-valued-tangles p.27
See more: hass-lagarias-pippenger-complexity p.8
Convention: the diagram is given by its combinatorial structure: crossings with four ends counterclockwise, `a` bottom and `b` top end points from the left, `edge` pairing them by the arcs, drawn in the strip (`TangleB.PD.IsPlanar`); `oddOver` tells if ends 1 and 3 are in front, `loops` counts free circles.
-/
structure PD (a b : ℕ) where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The arc that starts at the dart `d` ends at the dart `edge d`. -/
  edge : (Fin numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b) →
    (Fin numCrossings × ZMod 4) ⊕ (Fin a ⊕ Fin b)
  /-- Following an arc from its second end returns to its first end. -/
  edge_edge : ∀ d, edge (edge d) = d
  /-- The two ends of an arc are different darts. -/
  edge_ne : ∀ d, edge d ≠ d
  /-- Whether the strand through the ends `1` and `3` is in front. -/
  oddOver : Fin numCrossings → Bool
  /-- The number of closed components without crossings. -/
  loops : ℕ
  /-- The arcs are drawn in the strip: Euler's formula for the diagram on the sphere. -/
  planar : PD.IsPlanar edge := by decide

namespace PD

variable {a b : ℕ}

/-- The crossings of a diagram. -/
abbrev Crossing (D : PD a b) : Type := Fin D.numCrossings

/-- The darts of a diagram: the ends of strands at the crossings, and the end points on the bottom
and top lines. -/
abbrev Dart (D : PD a b) : Type := (D.Crossing × ZMod 4) ⊕ (Fin a ⊕ Fin b)

/-- The arcs of a diagram as a permutation of its darts: it exchanges the two ends of each
arc. -/
def edgePerm (D : PD a b) : Equiv.Perm D.Dart :=
  Function.Involutive.toPerm D.edge D.edge_edge

/-- The end of the strand across the crossing from the end `x`. -/
def opp (D : PD a b) (x : D.Crossing × ZMod 4) : D.Crossing × ZMod 4 := (x.1, x.2 + 2)

/-- Whether an end at a crossing lies on the strand in front. -/
def isOver (D : PD a b) (x : D.Crossing × ZMod 4) : Bool :=
  (decide (x.2 = 1 ∨ x.2 = 3)) == D.oddOver x.1

/-- An orientation of a tangle diagram: `out d` tells whether the strand is directed away from the
crossing, or from the end point, at the dart `d`.  An arc is directed away from exactly one of its
two ends, a strand that arrives at a crossing on one side is directed away from it on the opposite
side, and each closed component without crossings carries one of its two directions.  So a strand
enters the diagram at the end points `p` with `out p` true and leaves it at the others.

See more: khovanov-functor-valued-tangles p.27
Convention: as in `Diagram.PD.Orientation`, the orientation is a datum on an unoriented code; at an end point `out` is true when the strand starts there.
-/
structure Orientation (D : PD a b) where
  /-- Whether the strand is directed away from the crossing or end point at this dart. -/
  out : D.Dart → Bool
  /-- An arc is directed away from exactly one of its two ends. -/
  out_edge : ∀ d, out (D.edge d) = !out d
  /-- A strand leaves a crossing opposite to where it arrives. -/
  out_opp : ∀ x, out (Sum.inl (D.opp x)) = !out (Sum.inl x)
  /-- The direction of each closed component without crossings. -/
  loopDir : Fin D.loops → Bool

end PD

end TangleB
