import Canon.MarkedSurface.CurveDiagram

/-!
# Crossing windows

A skein relation resolves a crossing inside a small disc in which the diagram is just the two
strands which cross.  In a planar chart this disc may be taken to be a square, and the two strands
to be the two axes of the square.

## Main definition

* `Published2.MarkedSurface.IsCrossingWindow M K e`: the chart `e` shows a crossing of the diagram
  `K` in its unit square.
-/

namespace Published2.MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The planar chart `e` is a **crossing window** of the diagram `K` in the surface `S` with the set
`M` of marked points: the image of the chart contains the closed square of the points `x + iy` with
`|x| ≤ 1` and `|y| ≤ 1`, and over this square there is no marked point and the diagram is exactly
the union of the two axes `x = 0` and `y = 0`.  So it is the disc in which the crossing over the
origin is resolved.

See more: thurston-positive-basis-skein p.4
See more: muller-skein-cluster-marked-surfaces p.10
Convention: the disc around the crossing is the square of a topological chart with values in the complex plane, and `K` is the set of the points of the diagram. -/
def IsCrossingWindow (M K : Set S) (e : OpenPartialHomeomorph S ℂ) : Prop :=
  ∀ z : ℂ, |z.re| ≤ 1 → |z.im| ≤ 1 →
    z ∈ e.target ∧ e.symm z ∉ M ∧ (e.symm z ∈ K ↔ z.re = 0 ∨ z.im = 0)

end Published2.MarkedSurface
