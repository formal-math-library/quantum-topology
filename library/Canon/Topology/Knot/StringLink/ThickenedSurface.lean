/-
String links in a thickened surface, as a property of the links of arcs of `Canon.Clasper.Link`.
-/
import Canon.Clasper.Link
import Mathlib.Topology.UnitInterval

/-!
# String links over given points of a surface

A link of `n` arcs and no circle in the thickened surface `S × [0, 1]` is a string link over
points `x 0, …, x (n - 1)` of `S` when each arc climbs from the bottom copy of its point to the
top copy of the same point.

## Main definition

* `Clasper.Link.IsStringLink γ x`: the link `γ` of `n` arcs is an `n`-string link over the
  points `x`.
-/

open scoped Manifold ContDiff

namespace Clasper.Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ}
  {P : Fin n × Bool → S × unitInterval}

/-- A link `γ` of `n` arcs and no circle in the thickened surface `S × [0, 1]` is an `n`-string
link over the points `x 0, …, x (n - 1)` of `S` if, for every `i`, its `i`-th arc starts at the
bottom point `(x i, 0)` and ends at the top point `(x i, 1)`.

The arcs of a link in the sense of `Clasper.Link` are oriented and pairwise disjoint, and they
meet the boundary of the thickened surface only in their end points.  The source takes distinct
points in the interior of a connected oriented surface.  Here `S` is any manifold and `x` any
family of points; a link is a string link over `x` only if the points `x i` are distinct and lie
in the interior of `S`.  For `n = 0` the condition is empty.

See more: habiro-claspers p.38
See more: habiro-claspers p.37
See more: cdm-vassiliev-book p.29
See more: habiro-claspers p.38 -/
def IsStringLink (γ : Link (I.prod (𝓡∂ 1)) (S × unitInterval) P 0) (x : Fin n → S) : Prop :=
  ∀ i, γ.arc i 0 = (x i, 0) ∧ γ.arc i 1 = (x i, 1)

end Clasper.Link
