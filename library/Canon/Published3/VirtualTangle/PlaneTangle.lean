/-
Plane tangle diagrams as virtual tangle diagrams, and the integer tangles among them.
-/
import Canon.Diagram.RationalTangle
import Canon.Published3.VirtualTangle.Diagram

/-!
# Plane tangle diagrams as virtual tangle diagrams

A tangle diagram drawn in the strip without virtual crossings is a virtual tangle diagram.  Among
these are the integer tangles and the tangle `∞`, from which the rational tangles are built.  The
ends of a tangle diagram with four ends are its corners in counterclockwise order, `0` at the bottom
left, `1` at the bottom right, `2` at the top right and `3` at the top left.

## Main definitions

* `Published3.VirtualTangleDiagram.ofPlane`: the virtual tangle diagram of a plane tangle diagram.
* `Published3.VirtualTangleDiagram.zeroTangle`, `Published3.VirtualTangleDiagram.inftyTangle`: the
  tangles `0` and `∞`.
* `Published3.VirtualTangleDiagram.integerTangle`: the integer tangles.
-/

namespace Published3

namespace VirtualTangleDiagram

variable {a b : ℕ}

/-- The darts and end points of a plane tangle diagram with `n` crossings, `a` bottom and `b` top
end points, as the places of a virtual tangle diagram with `n` crossings and `a + b` ends. -/
def planeEnd (n a b : ℕ) :
    (Fin n × ZMod 4) ⊕ (Fin a ⊕ Fin b) ≃ BarNatan.ArcEnd (Fin n) (fun _ => 4) (a + b) :=
  (Equiv.sumComm _ _).trans
    (Equiv.sumCongr (TangleB.PD.boundaryEquiv a b) (Equiv.sigmaEquivProd (Fin n) (Fin 4)).symm)

/-- A plane tangle diagram as a virtual tangle diagram, one without virtual crossings: it has the
same crossings, arcs and closed curves.

See more: standard textbooks
Convention: the ends are numbered counterclockwise on the boundary of the strip, those on the bottom line from left to right and then those on the top line from right to left. -/
def ofPlane (D : TangleB.PD a b) : VirtualTangleDiagram (a + b) where
  numCrossings := D.numCrossings
  arcs :=
    { pair x := planeEnd D.numCrossings a b (D.edge ((planeEnd D.numCrossings a b).symm x))
      pair_pair x := by
        rw [Equiv.symm_apply_apply, D.edge_edge, Equiv.apply_symm_apply]
      pair_ne x h := D.edge_ne _ ((Equiv.eq_symm_apply _).2 h)
      loops := D.loops }
  oddOver := D.oddOver

/-- The zero tangle: two horizontal arcs without crossings, one between the two top ends and one
between the two bottom ends.

See more: tuzun-sikora-jones-unknot p.4 -/
def zeroTangle : VirtualTangleDiagram 4 :=
  ofPlane (Diagram.rationalTangle [0])

/-- The infinity tangle: two vertical arcs without crossings, one between the two left ends and one
between the two right ends.

See more: tuzun-sikora-jones-unknot p.4 -/
def inftyTangle : VirtualTangleDiagram 4 :=
  ofPlane (Diagram.rationalTangle [])

/-- The integer tangle `a`: a horizontal row of `|a|` crossings, in which two strands are twisted
about each other.  The over strand has positive slope at every crossing if `a` is positive, and
negative slope if `a` is negative.

See more: tuzun-sikora-jones-unknot p.3 -/
def integerTangle (a : ℤ) : VirtualTangleDiagram 4 :=
  ofPlane (Diagram.rationalTangle [a])

end VirtualTangleDiagram

end Published3
