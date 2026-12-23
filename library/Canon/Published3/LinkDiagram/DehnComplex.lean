/-
The Dehn complex of a link diagram.
-/
import Canon.Published3.LinkDiagram.Region
import Canon.Published3.Topology.SquareComplex

/-!
# The Dehn complex

The complement of a link is homotopy equivalent to a complex that one reads off a connected diagram.
Its squares are the crossings of the diagram and its edges are the regions.  Its fundamental group
is the group of the link in Dehn's presentation, and for prime alternating diagrams it is
nonpositively curved.

## Main definitions

* `Published3.LinkDiagram.dehnComplex D`: the Dehn complex of the diagram `D`.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The **Dehn complex** of the link diagram `D`, a square complex in the complement of the link.
There is one vertex below the plane of the diagram, `false`, and one above it, `true`.  Each region
of the diagram gives an edge, which leads from the lower vertex through the region to the upper one.
Each crossing gives a square, which lies between the two strands: its boundary runs through the
four regions at the crossing in turn, and on the way from one to the next it passes below the
overcrossing strand and above the undercrossing strand.

See more: standard textbooks
Convention: the source's case is a connected diagram with crossings, whose regions are discs; in general the regions are those of `Region`. -/
def dehnComplex (D : PD) : SquareComplex Bool (Region D) D.Crossing where
  ends _ b := b
  side c i := (regionAt D (c, i + 1), !D.isOver (c, i))
  ends_side c i := by simp [D.isOver_rot]

end Published3.LinkDiagram
