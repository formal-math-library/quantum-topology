/-
The reflection of an oriented link diagram in a line of its plane.
-/
import Canon.Published3.Diagram.ReflectedDiagram

/-!
# Reflected oriented link diagrams

An oriented link diagram in the plane can be reflected in a line of the plane: the curves keep the
directions in which they run, and the strands that pass over still pass over.  The new diagram is
one of the mirror image of the oriented link, and every crossing changes its sign.

## Main definitions

* `Published3.OrientedAbstractLinkDiagram.reflect`: the reflected oriented diagram.
-/

namespace Published3.OrientedAbstractLinkDiagram

/-- The **reflected oriented diagram**: the diagram reflected in a line of the plane, as in
`Published3.AbstractLinkDiagram.reflect`, together with the images of its directed curves.  The
curve leaves a crossing of the reflected diagram at an end when the original curve leaves at the
end of which this is the image.  The result is a diagram of the mirror image of the link.

See more: standard notion (the horizontal mirror image of a diagram: J. Green, A table of virtual knots)
See more: lipshitz-sarkar-khovanov-homotopy-type p.55
Convention: Lipshitz and Sarkar reflect a diagram and then change all its crossings; here only the first step is taken, and the curves carry their directions along. For an abstract diagram, reflecting means that the orientation of its surface is reversed. -/
def reflect (X : OrientedAbstractLinkDiagram) : OrientedAbstractLinkDiagram where
  toAbstractLinkDiagram := X.toAbstractLinkDiagram.reflect
  out d := X.out (d.1, -d.2)
  out_edge d := by
    show X.out ((X.edge (d.1, -d.2)).1, -(-(X.edge (d.1, -d.2)).2)) = _
    rw [neg_neg]
    exact X.out_edge _
  out_add_two c i := by
    have h : -(i + 2) = -i + 2 := by revert i; decide
    show X.out (c, -(i + 2)) = _
    rw [h]
    exact X.out_add_two c (-i)

end Published3.OrientedAbstractLinkDiagram
