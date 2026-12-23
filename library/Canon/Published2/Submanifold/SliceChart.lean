/-
Slice charts of submanifolds, and slice charts measuring the angle along a knot.
-/
import Canon.Knot.Basic
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Slice charts

A chart of an `n`-manifold is a slice chart for a subset if the subset becomes a coordinate plane in
it: the set where some of the coordinates vanish. Around a point of a knot there are slice charts in
which the first coordinate is, along the knot, the angle measured from that point.

## Main definitions

* `Published2.Submanifold.IsSliceChart e S A`: in the chart `e` the subset `S` is the plane on which
  the coordinates in `A` vanish.
* `Published2.Submanifold.IsAngleChart K t e`: `e` is a slice chart for the knot `K` around the
  point `K 0 t`, with the angle from this point as its first coordinate.
-/

open Set
open scoped Manifold ContDiff

namespace Published2.Submanifold

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The chart `e` of the smooth `n`-manifold `M` is a **slice chart** for the subset `S` of `M`: the
points of `S` in the domain of `e` are those at which the coordinates with an index in `A` vanish.
If `A` has `n - k` elements, a subset with such a chart around each of its points is an embedded
submanifold of dimension `k`.

Original citation: Lee, Introduction to Smooth Manifolds.
See more: standard notion (Friedl, Algebraic topology I–VI, §6.4, definition of submanifold, chart of type (α),
and §6.6)
Convention: any coordinates may take the roles of the last ones, and their constant values are zero; `S` may miss the domain of `e`. -/
structure IsSliceChart [IsManifold (𝓡 n) ∞ M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (S : Set M) (A : Set (Fin n)) :
    Prop where
  /-- The chart belongs to the smooth structure. -/
  mem_maximalAtlas : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M
  /-- In the chart the subset is a coordinate plane. -/
  mem_iff : ∀ x ∈ e.source, x ∈ S ↔ ∀ i ∈ A, e x i = 0

/-- The chart `e` is a slice chart for the parametrised knot `K` around its point with the parameter
`t`, and the first coordinate is the **angle** along the knot measured from this point: the knot is
the first coordinate axis, and its point with the parameter `t + s` has the coordinates
`(s, 0, …, 0)`.

See more: standard textbooks
Convention: angles lie between `-π` and `π`, and grow in the direction of the knot. -/
structure IsAngleChart [IsManifold (𝓡 n) ∞ M] [NeZero n] (K : Knot.Link (𝓡 n) M 1) (t : ℝ)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) : Prop
    extends IsSliceChart e K.carrier {0}ᶜ where
  /-- The point lies in the domain of the chart. -/
  mem_source : K 0 t ∈ e.source
  /-- Along the knot the first coordinate is the angle from the point. -/
  apply_zero : ∀ s ∈ Ioo (-Real.pi) Real.pi, K 0 (t + s) ∈ e.source → e (K 0 (t + s)) 0 = s

end Published2.Submanifold
