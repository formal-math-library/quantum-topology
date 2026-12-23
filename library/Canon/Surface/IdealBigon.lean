/-
The ideal bigon.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# The ideal bigon

An ideal bigon, or ideal biangle, is a closed disc without two points of its boundary circle.
What is left of the circle consists of two open arcs, the edges of the bigon, and the bigon is
diffeomorphic to a closed strip between two parallel lines of the plane.  Bigons appear when a
punctured surface is split along the edges of an ideal triangulation: every edge is replaced
by a bigon.

## Main definitions

* `Surface.idealBigon p q`: the closed unit disc of `ℂ` without the points `p`, `q` of the unit
  circle.
-/

namespace Surface

/-- The *ideal bigon*, or ideal biangle, with the ideal vertices `p` and `q`: the closed unit
disc of `ℂ` without the two points `p` and `q` of its boundary circle.

The points of norm `1` that remain form the boundary of the bigon.  For `p ≠ q` they make up
two open arcs of the circle, the edges of the bigon, and the bigon is diffeomorphic to a closed
strip between two parallel lines, the two edges going to the two lines.

See more: bonahon-wong-quantum-traces p.16
See more: bonahon-wong-representations-I p.19; bonahon-wong-quantum-traces p.16 ; bonahon-wong-representations-I p.19
Convention: the closed disc is the closed unit disc of `ℂ`, and the deleted points are any two points `p`, `q` of the unit circle; the source takes them distinct, and for `p = q` the set is the disc without one boundary point, which is not an ideal bigon. -/
def idealBigon (p q : Circle) : Set ℂ :=
  Metric.closedBall 0 1 \ {(p : ℂ), (q : ℂ)}

end Surface
