import Canon.Published2.Pseudomanifold.BoundaryCycle
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# Spanning discs

A closed polygon in space is unknotted when it bounds an embedded piecewise linear disc.  Such a
disc is given here by a triangulation whose boundary edges are the edges of the polygon.

## Main definitions

* `Published2.IsSpanningDisc D c`: the triangulated disc `D` spans the closed polygon `c`.
-/

namespace Published2

/-- The complex `D` in the real vector space `E`, for instance in `ℝ³`, is a *spanning disc* of the
closed polygon with the successive vertices `c 0, c 1, …, c (m - 1)`: it is a triangulated piecewise
linear disc, and the edges in its boundary are exactly the edges of the polygon, the segments from
`c i` to `c (i + 1)`.

See more: hass-lagarias-pippenger-complexity p.8
Convention: the disc comes with a triangulation and the polygon with its vertices, numbered by the integers modulo `m`; they are the vertices in the boundary of the triangulation. -/
def IsSpanningDisc {E : Type*} [AddCommGroup E] [Module ℝ E] (D : Geometry.SimplicialComplex ℝ E)
    {m : ℕ} (c : ZMod m → E) : Prop :=
  D.IsCombinatorialBall 2 ∧ Pseudomanifold.IsBoundaryCycle D.toPreAbstractSimplicialComplex c

end Published2
