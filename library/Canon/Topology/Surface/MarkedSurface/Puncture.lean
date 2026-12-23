/-
Punctures of a surface with marked points.
-/
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Punctures of a marked surface

A surface with marked points is a pair `(S, M)`: a surface `S`, with or without boundary, and a
finite set `M` of points of `S`. The marked points in the interior of `S` are its punctures; the
others lie on the boundary.

## Main definition

* `MarkedSurface.IsPuncture 𝓜 M p`: the point `p` is a marked point of `(S, M)` in the interior
  of `S`.
-/

namespace MarkedSurface

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (𝓜 : ModelWithCorners ℝ E H) {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The point `p` is a puncture of the marked surface `(S, M)`: it is one of the marked points, and
it lies in the interior of `S`, not on the boundary.

The surface `S` is a manifold with boundary, modelled by `𝓜` (for a surface, on the closed
half-plane; on the plane when there is no boundary), and `M` is the finite set of its marked
points. No further condition is put on the pair: `S` need not be compact, and `M` may be empty or
miss the boundary.

See more: fomin-shapiro-thurston-triangulated-surfaces p.5
See more: fomin-shapiro-thurston-triangulated-surfaces p.5
Convention: `S` is taken together with its boundary (the closure of the source's surface), so that marked points are points of `S`; connectedness, the orientation and the complex structure of `S` play no part in the notion and are not asked for. -/
def IsPuncture (M : Finset S) (p : S) : Prop :=
  p ∈ M ∧ 𝓜.IsInteriorPoint p

end MarkedSurface
