/-
Two-edge cuts of link diagrams.
-/
import Canon.Diagram.Reidemeister

/-!
# Two-edge cuts

A closed curve that meets a link diagram in exactly two points and has crossings on both sides shows
the diagram as a knot sum.  This file gives such curves on the codes `Diagram.PD`, and the arcs that
one gets when the diagram is cut along the curve and the loose ends on each side are joined.  The
two diagrams formed by these arcs are in `Canon.Published3.Diagram.CutFactor`.

## Main definitions

* `Published3.TwoEdgeCut D`: a two-edge cut of the link diagram `D`.
* `Published3.TwoEdgeCut.closedArc`: the arcs of `D` closed up along the cut.
-/

open Diagram

namespace Published3

/-- A **two-edge cut** of the link diagram `D`: a simple closed curve `γ` in the plane of
projection, up to isotopy, that meets `D` in exactly two points, which lie on two different arcs and
are no crossings.  On the code the curve is given by what lies inside and outside of it.  A crossing
`c` lies inside if `side c` is true, and a component without crossings if `loopSide` is.  The curve
crosses exactly the arcs that lead from a crossing outside to a crossing inside; there are two of
them, and `fst` and `snd` are their outer ends.

So there are crossings on both sides of the curve.  Since the diagram is drawn on the sphere, the
two arcs lie between the same two regions, and the curve runs through these.

See more: purcell-hyperbolic-knot-theory p.18
See more: fkp-guts-surfaces-colored p.48
Convention: the curve is recorded by the crossings and circles inside it and by the two arcs that it crosses, in an order; curves that cross one arc twice are left out, since in a connected diagram they have no crossing on one side. -/
structure TwoEdgeCut (D : PD) where
  /-- Whether a crossing lies inside the curve. -/
  side : D.Crossing → Bool
  /-- Whether a component without crossings lies inside the curve. -/
  loopSide : Fin D.loops → Bool
  /-- The outer end of the first arc that the curve crosses. -/
  fst : D.Dart
  /-- The outer end of the second arc that the curve crosses. -/
  snd : D.Dart
  /-- The two arcs are different, and they are the arcs that lead from the outside to the inside. -/
  crosses : fst ≠ snd ∧
    ∀ d : D.Dart, side d.1 = false ∧ side (D.edge d).1 = true ↔ d = fst ∨ d = snd

/-- The **arcs closed up** along a two-edge cut of a link diagram: the two arcs that the curve
crosses are cut, their two outer ends are joined to each other, and so are their two inner ends;
every other arc is kept.  The arc that leaves a crossing at the dart `d` now ends at the dart
`C.closedArc d`, on the same side of the curve.

See more: purcell-hyperbolic-knot-theory p.18
See more: fkp-guts-surfaces-colored p.48 -/
def TwoEdgeCut.closedArc {D : PD} (C : TwoEdgeCut D) : D.Dart → D.Dart := detach D.edge C.fst C.snd

end Published3
