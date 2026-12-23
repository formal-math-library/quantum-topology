/-
The link diagrams of the closed networks of the planar algebra BMW.
-/
import Canon.PlanarAlgebra.BMW.LinkReading
import Canon.Lemmas.BMWPlanar.ClosedReading
import Canon.Diagram.Basic

/-!
# Link diagrams of closed networks labelled by `R` and `Q`

A closed network whose boxes are labelled by the two labels of BMW is the picture of an
unoriented link diagram: every box is a crossing, the strings are the arcs, and the label tells
which of the two strands passes over.  This file makes the code of that diagram of the reading of
a list of slices (`Canon/PlanarAlgebra/BMW/LinkReading.lean`), which follows the strings from the
top slice to the bottom slice.

## Main definitions

* `PlanarAlgebraB.BMW.diagramOfWord`: the code read off a list of slices.
* `PlanarAlgebraB.BMW.linkDiagrams`: the codes of the link diagram of a closed network.
-/

namespace PlanarAlgebraB

namespace BMW

/-- The code without crossings and with `loops` components. -/
def circles (loops : ℕ) : Diagram.PD where
  numCrossings := 0
  edge := id
  edge_edge := fun _ => rfl
  edge_ne := fun d => d.1.elim0
  isOver := fun _ => false
  isOver_rot := fun c => c.elim0
  loops := loops

/-- The code of the link diagram drawn by a list of slices that is a closed network: the boxes
are the crossings, numbered from the top, the upper left, lower left, lower right and upper
right end points of a box are the darts 0, 1, 2, 3 of its crossing, the arcs are the pairs of
end points of boxes joined by a string, the components without crossings are the closed strings
without boxes, and at a box labelled `R` the strand through the darts 1 and 3 passes over, at a
box labelled `Q` the other one.  For a list of slices that is not a closed network the value is
the code without components. -/
def diagramOfWord (w : List (Slice Label)) : Diagram.PD :=
  if h : Valid false 0 w 0 ∨ Valid true 0 w 0 then
    { numCrossings := (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
      edge := partner (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.length
        (w.foldl readSlice ([], [], 0, [], 0)).2.1
      edge_edge := fun d => h.elim (partner_partner_of_valid · d) (partner_partner_of_valid · d)
      edge_ne := fun d => h.elim (partner_ne_of_valid · d) (partner_ne_of_valid · d)
      isOver := Diagram.PD.overOfOdd fun c =>
        (w.foldl readSlice ([], [], 0, [], 0)).2.2.2.1.getD c.1 false
      isOver_rot := Diagram.PD.overOfOdd_rot _
      loops := (w.foldl readSlice ([], [], 0, [], 0)).2.2.1
      planar := ⟨h.elim isPlanarPairing_partner_of_valid isPlanarPairing_partner_of_valid⟩ }
  else circles 0

/-- The codes of the unoriented link diagram of a closed network labelled by `R` and `Q`, each
box being read as a crossing: one code for every list of slices that represents the network.

See more: jones-planar-algebras-i p.28; jones-planar-algebras-i p.32
Convention: R is the crossing whose strand from lower left to upper right passes over, so joining its two right end points makes a curl of writhe +1, and Q the other; a slice that finds no string ends is skipped, which does not occur for a closed network.
-/
def linkDiagrams {s : Bool} (T : TangleB Label s 0 0) : Set Diagram.PD :=
  {D | ∃ (w : List (Slice Label)) (h : Valid s 0 w 0), TangleB.ofWord w h = T ∧ D = diagramOfWord w}

end BMW

end PlanarAlgebraB
