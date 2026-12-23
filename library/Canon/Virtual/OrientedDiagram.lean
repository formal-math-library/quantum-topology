/-
Oriented virtual link diagrams and their writhe.
-/
import Canon.Virtual.LinkDiagram

/-!
# Oriented virtual link diagrams

An oriented virtual link diagram is a virtual link diagram together with a direction on each of
its curves.  Its classical crossings have signs; a virtual crossing has none.

## Main definitions

* `Virtual.OrientedDiagram`: an oriented virtual link diagram.
* `Virtual.OrientedDiagram.writhe`: the sum of the signs of its classical crossings.
* `Virtual.LinkDiagram.numVirtual`: the number of virtual crossings of a diagram.
-/

namespace Virtual

/-- An oriented virtual link diagram: a generic picture of closed curves in the plane, each double
point marked classical or virtual (`Virtual.LinkDiagram`), with a direction on every curve
(`Diagram.PD.Orientation`), which goes straight on at each double point.

See more: dye-kauffman-virtual-crossing-number p.1
Convention: the picture is given by its code, up to isotopy of the sphere and the places of its pieces; it may have no curve at all, so statements about the sources' non-empty diagrams assume a component. -/
structure OrientedDiagram extends LinkDiagram where
  /-- The directions of the curves. -/
  orientation : code.Orientation

/-- The number of virtual crossings of a diagram. -/
def LinkDiagram.numVirtual (D : LinkDiagram) : ℕ :=
  (Finset.univ.filter fun c => D.isVirtual c = true).card

/-- The number of classical crossings of a diagram. -/
def LinkDiagram.numClassical (D : LinkDiagram) : ℕ :=
  (Finset.univ.filter fun c => D.isVirtual c = false).card

namespace OrientedDiagram

/-- The writhe `w(K)` of an oriented virtual link diagram: the sum of the signs `+1` and `-1` of
its classical crossings.  Virtual crossings do not count.

See more: dye-kauffman-virtual-crossing-number p.4
Convention: a classical crossing is positive by the right-handed rule, as for `Diagram.PD.sign`. -/
def writhe (X : OrientedDiagram) : ℤ :=
  ∑ c : X.ClassicalCrossing, X.code.sign X.orientation c

end OrientedDiagram

end Virtual
