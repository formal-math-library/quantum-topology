/-
The product of two stated tangles of a surface.
-/
import Canon.Skein.TangleMonoid

/-!
# Stacking stated tangles

Stated tangles of a surface `S` are multiplied by placing one above the other in the thickened
surface.

## Main definition

* `Published2.StatedTangle.stack α β`: the stated tangle `α` stacked above the stated tangle `β`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.StatedTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]

/-- The product `α β` of two stated tangles of the surface `S`: the result of stacking `α` above
`β`. The heights of `α` are changed by `t ↦ exp t` and become positive, those of `β` by
`t ↦ -exp (-t)` and become negative, and the product is the union of the two. Every end keeps its
state.

See more: le-triangular p.7
See more: costantino-le-stated-skein p.12
Convention: the thickened surface is S × ℝ instead of S × (0, 1), and it is cut at height 0 instead of 1/2; the product is formed by two fixed changes of height, which are isotopies, and not only up to isotopy. -/
def stack (α β : Skein.StatedSurfaceTangle I S) : Skein.StatedSurfaceTangle I S :=
  Skein.StatedTangle.stack α β

end Published2.StatedTangle
