/-
Planar tangles without labels, after V. F. R. Jones, Planar algebras I, section 1.
-/
import Canon.PlanarAlgebra.Tangle

/-!
# Planar tangles

The part of a planar network inside the standard `k`-box, when the network crosses the boundary
of the box at its `2k` marked points only and the region at the corner `(0,0)` is positively
oriented, is a planar `k`-tangle.  Here the tangles are those of `PlanarAlgebraB.TangleB`, taken
up to isotopy, whose boxes carry nothing.

## Main definitions

* `PlanarAlgebraB.Unlabelled`: what a box without label carries: nothing.
* `PlanarAlgebraB.PlanarTangle`: planar `k`-tangles.
-/

namespace PlanarAlgebraB

/-- What a box without label carries: nothing, in one way, for each size of box. -/
abbrev Unlabelled (_k : ℕ) : Type :=
  PUnit

/-- A planar `k`-tangle, up to isotopy fixing the boundary of the standard `k`-box: the part
inside the box of a planar network that crosses the boundary of the box at its `2k` marked
points, `k` on the top edge and `k` on the bottom edge, the region at the far left of the box,
around its corner `(0,0)`, being positively oriented.  The boxes carry no label; the tangles
with labelled boxes are those of `TangleB`.

See more: jones-planar-algebras-i p.15
Convention: tangles are taken up to isotopy fixing the boundary of the box, as the tangles of `TangleB` in generic position with unshaded (positively oriented) far left region, `k` end points on each of the two edges and boxes without labels. -/
abbrev PlanarTangle (k : ℕ) : Type :=
  TangleB Unlabelled false k k

end PlanarAlgebraB
