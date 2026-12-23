/-
The planar arc diagram that underlies an oriented planar arc diagram.
-/
import Canon.BarNatan.OrientedPlanarArcDiagram

/-!
# Forgetting the directions of the arcs

An unoriented planar arc diagram is an oriented one without the directions of its arcs.  This file
has the map from oriented to unoriented planar arc diagrams.

## Main definition

* `Published3.forgetOrientation D`: the oriented planar arc diagram `D` without the directions of
  its arcs.
-/

namespace Published3

open BarNatan

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ss : ι → List Bool} {s : List Bool}

/-- The **unoriented planar arc diagram** that underlies an oriented one: the arcs keep their
places, and the directions of the arcs between marked points and of the closed arcs are forgotten.
Of the strings of in and out symbols along the circles only their lengths remain, the numbers of
marked points.

See more: bar-natan-tangles-cobordisms p.22
See more: bar-natan-tangles-cobordisms p.23 -/
def forgetOrientation (D : OrientedPlanarArcDiagram ι ss s) :
    PlanarArcDiagram ι (fun i => (ss i).length) s.length :=
  D.toPlanarArcDiagram

end Published3
