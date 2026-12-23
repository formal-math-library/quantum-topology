import Mathlib.Analysis.Complex.Circle
import Mathlib.Data.Set.Card

/-!
# The intersection vector of a knot relative to a collection of arcs

Let `(Σ, P)` be a marked surface, `∆` a `P`-triangulation of it, a collection of `P`-arcs called
its edges, and `α` a `P`-knot. The intersection vector of `α` relative to `∆` is the function on
`∆` whose value at an edge `a` is the number `|α ∩ a|` of the points which `α` and `a` share,
a knot and an arc being identified with their images in `Σ`. The source uses it for a
`∆`-normal knot `α`, one with `|α ∩ a| = µ(α, a)` for every edge `a`; its values are then the
geometric intersection numbers of `α` with the edges.

## Main definition

* `Skein.PointedSurface.intersectionVector α Δ`: the intersection vector of the map
  `α` of the circle relative to the family `Δ` of maps of the interval.
-/

namespace Skein.PointedSurface

/-- The **intersection vector** `k_{α,∆}` of a knot `α : S¹ → Σ` relative to a collection `∆`
of arcs `[0, 1] → Σ`, the edges: the function on the edges whose value at the edge `a` is the
integer `|α ∩ a|`, the number of the points of `Σ` which lie on `α` and on `a`. The knot and
the edge are identified with their images, so a point is counted once, however often it is
passed.

See more: le-quantum-teichmuller-trace-map p.32
See more: le-quantum-teichmuller-trace-map p.32
Convention: defined for any map α of the circle and any family ∆ of maps of the interval, indexed by a type ι, into any type; the source takes a P-triangulation ∆ of a marked surface and a ∆-normal P-knot α. The number of common points is `Set.ncard`: it is 0 when they are infinitely many. -/
noncomputable def intersectionVector {F ι : Type*} (α : Circle → F)
    (Δ : ι → Set.Icc (0 : ℝ) 1 → F) : ι → ℤ :=
  fun a => ((Set.range α ∩ Set.range (Δ a)).ncard : ℤ)

end Skein.PointedSurface
