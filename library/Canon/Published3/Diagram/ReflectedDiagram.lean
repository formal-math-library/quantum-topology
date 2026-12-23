/-
The reflection of a link diagram in a line of its plane.
-/
import Canon.Published3.Diagram.AbstractLinkDiagram

/-!
# Reflected link diagrams

A link diagram in the plane can be reflected in a line of the plane.  The strands that pass over
still pass over, but the ends of strands at a crossing now follow one another in the opposite
order.  The new diagram is one of the mirror image of the link, for the reflection of space in the
vertical plane through the line.  It need not be the diagram with all crossings changed, which is
the one of the reflection in the plane of the diagram itself.

On an abstract link diagram, whose surface is not the plane, the same operation reverses the
orientation of the surface.

## Main definitions

* `Published3.AbstractLinkDiagram.reflect`: the reflected diagram.
-/

namespace Published3.AbstractLinkDiagram

/-- The **reflected diagram**: the diagram `A` reflected in a line of the plane, say across the
`y`-axis, with no crossing changed.  It has the same crossings and the same curves.  The end number
`i` at a crossing of the reflected diagram is the image of the end number `-i`, so the ends number
`0` and `2` keep their names and the ends number `1` and `3` exchange theirs; this makes the images
of the four ends, whose cyclic order is reversed, counterclockwise again.

See more: standard notion (the horizontal mirror image of a diagram: J. Green, A table of virtual knots)
See more: lipshitz-sarkar-khovanov-homotopy-type p.55
Convention: no crossing is changed; Lipshitz and Sarkar reflect a diagram and then change all its crossings, and only the reflection is taken here; for an abstract diagram, reflecting means that the orientation of its surface is reversed. -/
def reflect (A : AbstractLinkDiagram) : AbstractLinkDiagram where
  numCrossings := A.numCrossings
  edge d := ((A.edge (d.1, -d.2)).1, -(A.edge (d.1, -d.2)).2)
  edge_edge d := by simp [A.edge_edge]
  edge_ne d h := by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact A.edge_ne (d.1, -d.2) (Prod.ext h1 (neg_eq_iff_eq_neg.1 h2))
  isOver d := A.isOver (d.1, -d.2)
  isOver_add_one c i := by
    have h := A.isOver_add_one c (-(i + 1))
    rw [neg_add, neg_add_cancel_right] at h
    rw [h, Bool.not_not, neg_add]
  loops := A.loops

end Published3.AbstractLinkDiagram
