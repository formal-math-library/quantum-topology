/-
The longitude of a knot determined by a tube, as a closed curve in the knot complement.
-/
import Canon.Knot.Peripheral

/-!
# The longitude determined by a tube

A tube of a knot identifies a neighbourhood of the knot with the solid torus `S¹ × D²`, the knot
being the core `S¹ × {0}`.  The circle `S¹ × {1}` on the boundary torus then runs alongside the
knot and does not meet it: it is the longitude, or parallel, that belongs to the tube.

## Main definitions

* `Published2.TubeLongitude.longitude h`: the longitude of a tube, a closed curve in the complement
  of the knot.

The element of the knot group that this curve represents is `Knot.IsTube.parallel`.
-/

namespace Published2.TubeLongitude

variable {M : Type*} [TopologicalSpace M] {K : Set M}
  {ν : Circle × Metric.closedBall (0 : ℂ) 1 → M}

/-- The **longitude** of the knot `K` determined by the tube `ν` of `K`, also called the parallel:
the closed curve `z ↦ ν (z, 1)` on the boundary torus of the tube, in the complement of `K`.  It
runs once along the knot.  How often it winds around the knot depends on the tube.

See more: clay-rolfsen-ordered-groups p.61
Convention: any tube is allowed, so that the curve need not be null-homologous in the complement, the case that the source singles out as the preferred longitude; the ambient space is arbitrary, the source's being the 3-sphere. -/
noncomputable def longitude (h : Knot.IsTube K ν) : C(Circle, ↥Kᶜ) where
  toFun z := h.boundaryTorus (z, 1)
  continuous_toFun := by fun_prop

end Published2.TubeLongitude
