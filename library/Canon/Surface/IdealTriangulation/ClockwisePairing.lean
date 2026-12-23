/-
The immediate-clockwise pairing of two edges of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation.SkewAdjacency

/-!
# The immediate-clockwise pairing of two edges

Two arcs of a triangulation of a marked surface are compared through their ends.  Each arc has
two ends, and an end of one arc may be the next end of the triangulation after an end of the
other, turning clockwise about a marked point that they share.  Counting these pairs of ends
with signs gives an integer, the pairing of the two arcs.  The pairings of all pairs of arcs are
the entries of the skew-adjacency matrix of the triangulation.

## Main definitions

* `Surface.IdealTriangulation.clockwisePairing`: the immediate-clockwise pairing of two edges of
  an ideal triangulation.
-/

namespace Surface.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [DecidableEq E]

/-- The *immediate-clockwise pairing* `Q^Δ_{x,y}` of two edges `x`, `y` of an ideal
triangulation `T`: the sum over the four pairs of an end of `x` and an end of `y` of the
integer that is `1` when the end of `y` is the next end of the triangulation after the end of
`x`, turning clockwise about a vertex that they share, `-1` when the end of `x` is the next one
after the end of `y`, and `0` otherwise.

It is the entry at `x`, `y` of the skew-adjacency matrix of the triangulation,
`Surface.IdealTriangulation.skewAdjacency`.  Two ends are consecutive exactly at a corner of a
face, so the pairing is the number of corners at which `x` is followed counterclockwise around
the face by `y`, minus the number of corners at which `y` is followed by `x`.  The folded side of
a self-folded triangle, which needs a puncture, pairs to zero with every edge.

See more: muller-skein-cluster-marked-surfaces p.23; muller-skein-cluster-marked-surfaces p.23
Convention: the sides `0, 1, 2` of a face are listed counterclockwise, so at their common vertex the end of the side `k + 1` is immediately clockwise of the end of the side `k`; punctures, which the source excludes, are allowed, with the same count of ends. -/
def clockwisePairing (T : IdealTriangulation S F E) (x y : E) : ℤ :=
  T.skewAdjacency x y

end Surface.IdealTriangulation
