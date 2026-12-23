/-
Colourings of unoriented tangle diagrams and of their regions by symmetric quandles.
-/
import Canon.Published2.SymmetricQuandle.Region
import Canon.Tangle.PlanarDiagram

/-!
# Colourings of tangle diagrams by symmetric quandles

The arcs and the regions of a tangle diagram in a strip are coloured like those of a link diagram.
The end points on the two lines that bound the strip are end points of arcs, and there is no
condition on the colours there.  The regions are those of connected diagrams, where the boundary of
the strip connects the arcs that end on it.

## Main definitions

* `Published2.SymmetricQuandle.TangleColouring P ρ`: the colourings of the arcs.
* `Published2.SymmetricQuandle.TangleRegionColouring hP C A`: the colourings of the regions.
-/

open Quandles

namespace Published2.SymmetricQuandle

variable {X : Type*} [Quandle X] {a b : ℕ}

/-- A *colouring* of the unoriented tangle diagram `P` by the quandle `X` with the good involution
`ρ`.  It gives an element of `X` to every directed arc, and to the arc with the opposite direction
the image of this element under `ρ`.  An over strand keeps its colour across a crossing.  If the
over strand has the colour `y` in one of its directions and the under strand, in a direction that
crosses it from right to left, has the colour `x` before the crossing, it has the colour `x * y`
behind it.

See more: standard notion (Kamada and Oshiro, Homology groups of symmetric quandles and cocycle invariants of links and surface-links)
Convention: `x * y` is written `y ◃ x`; a direction stands for the normal that points to its left; the colour at a dart is that of the arc directed away from the crossing or from the end point, and a component without crossings is coloured in one fixed direction. -/
@[ext]
structure TangleColouring (P : TangleB.PD a b) (ρ : GoodInvolution X) where
  /-- The colour of the arc through a dart, directed away from it. -/
  dart (d : P.Dart) : X
  /-- The colour of a closed component without crossings. -/
  loop (i : Fin P.loops) : X
  /-- At its two ends an arc has opposite directions. -/
  dart_edge : ∀ d, dart (P.edge d) = ρ (dart d)
  /-- The over strand keeps its colour across a crossing. -/
  dart_over : ∀ x, P.isOver x = true → dart (Sum.inl (P.opp x)) = ρ (dart (Sum.inl x))
  /-- The rule for the under strand: the next dart of the over strand has `x` on its right. -/
  dart_under : ∀ x, P.isOver x = false →
    dart (Sum.inl (P.opp x)) = ρ (dart (Sum.inl (x.1, x.2 + 1)) ◃ dart (Sum.inl x))

/-- A *colouring of the regions* of an unoriented tangle diagram `P` by a set `Y` on which a
symmetric quandle acts, for a colouring `C` of its arcs.  If an arc with one of its two directions
has the colour `x` and the region on its right has the colour `r`, the region on its left has the
colour `r · x`.

A region is coloured at its corners: the corner at a dart lies on the right of the arc that leaves
the crossing or the end point there.  At the boundary of the strip a region has corners at two end
points, which follow each other on the boundary.

See more: standard notion (Carter, Silver and Williams, Three dimensions of knot coloring)
Convention: the leftmost end points of the two lines belong to one region, at the left end of the strip, and so do the rightmost ones; the diagram is connected, together with the boundary of the strip if arcs end there, since its code does not tell how several pieces lie in the strip. -/
@[ext]
structure TangleRegionColouring {P : TangleB.PD a b}
    (hP : TangleB.PD.numPieces P.edge + P.loops = 1) {ρ : GoodInvolution X}
    (C : TangleColouring P ρ) {Y : Type*} (A : SetAction ρ Y) where
  /-- The colour of the region with a given corner. -/
  corner (d : P.Dart) : Y
  /-- The colour of the region on the right of a closed component without crossings. -/
  loop (i : Fin P.loops) : Y
  /-- The corners of a region have the same colour. -/
  corner_next : ∀ d, corner (TangleB.PD.rotPerm P.numCrossings a b (P.edge d)) = corner d
  /-- The rule for the two sides of an arc. -/
  corner_edge : ∀ d, corner (P.edge d) = A.toPerm (C.dart d) (corner d)

end Published2.SymmetricQuandle
