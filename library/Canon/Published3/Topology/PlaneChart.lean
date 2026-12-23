/-
Charts in which a set is a plane, charts in which two surfaces cross, and meridians.
-/
import Canon.FundamentalGroup.FreeLoop

/-!
# Plane charts and meridians

Near each of its points a locally flat surface in a 4-manifold is the plane `z = 0` of `ℂ × ℂ`, and
near a transverse intersection point two surfaces are the planes `z = 0` and `w = 0`.  The unit
circle of the first coordinate is then a meridian of the surface: it runs once around it in the
complement.  The same is true in every dimension, with `ℂ × E` in place of `ℂ × ℂ`.

The flat charts `Published3.FlatChart n k K` have their values in `ℝⁿ` and any open image.  The
charts of this file are those of codimension two with the whole model as image, written in the other
direction and with a complex coordinate across the surface, which gives the meridian.

## Main definitions

* `Published3.IsPlaneChart K e`: under the chart `e` the set `K` is the plane `z = 0`.
* `Published3.IsCrossingChart K L e`: under the chart `e` the sets `K` and `L` are the planes
  `z = 0` and `w = 0`.
* `Published3.IsPlaneChart.meridian`: the meridian circle of `K` at a point of a plane chart.
* `Published3.meridianClasses e w S x`: the elements of the fundamental group of `S` that this
  circle represents.
-/

open Topology

namespace Published3

variable {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]

/-- The map `e : ℂ × E → X` is a **plane chart** of the subset `K` of the space `X`, a chart in
which `K` is locally flat of codimension two: it is a homeomorphism onto an open subset of `X`, and
the points of `K` in this open subset are exactly the points `e (0, w)`.  For a surface in a
4-manifold `E` is `ℂ`, and for a knot in a 3-manifold it is `ℝ`.

See more: fnop-foundations-four-manifolds p.10
Convention: charts of type (α) in codimension two, written as the map from the model to the manifold and defined on the whole model, the normal coordinate first; `E` may be any space, and for a copy of `K` itself the chart is a trivialised tubular neighbourhood. -/
structure IsPlaneChart (K : Set X) (e : ℂ × E → X) : Prop where
  /-- The chart is a homeomorphism onto an open subset. -/
  isOpenEmbedding : IsOpenEmbedding e
  /-- In the chart, `K` is the plane `z = 0`. -/
  mem_iff : ∀ p, e p ∈ K ↔ p.1 = 0

/-- The map `e : ℂ × ℂ → X` is a **crossing chart** of the subsets `K` and `L` of the space `X`,
the local model of a transverse intersection point of two surfaces in a 4-manifold: it is a
homeomorphism onto an open subset of `X`, in which `K` is exactly the plane `z = 0` and `L` is
exactly the plane `w = 0`.  The point where they cross is `e (0, 0)`.

See more: fnop-foundations-four-manifolds p.81
See more: fnop-foundations-four-manifolds p.14
Convention: the local form of transversality, two perpendicular planes in one chart, written as a map defined on the whole model; no sign is attached to the crossing. -/
structure IsCrossingChart (K L : Set X) (e : ℂ × ℂ → X) : Prop extends IsPlaneChart K e where
  /-- In the chart, `L` is the plane `w = 0`. -/
  mem_right_iff : ∀ p, e p ∈ L ↔ p.2 = 0

/-- The **meridian** of `K` at the point `e (0, w)` of a plane chart: the circle `u ↦ e (u, w)`,
`|u| = 1`, in the complement of `K`.  It bounds the disc `|z| ≤ 1` over `w`, which meets `K` in its
centre alone.

See more: standard notion (meridian of a submanifold of codimension two)
Convention: a free loop, run counterclockwise in the normal coordinate of the chart; another chart may reverse its direction. -/
def IsPlaneChart.meridian {K : Set X} {e : ℂ × E → X} (h : IsPlaneChart K e) (w : E) :
    C(Circle, ↥Kᶜ) where
  toFun u := ⟨e (u, w), fun hu => u.coe_ne_zero ((h.mem_iff _).1 hu)⟩
  continuous_toFun := (h.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _

/-- The **meridians** in the set `S`, at its point `x`, that a chart `e` gives over its point `w`:
the elements of the fundamental group of `S` at `x` that are represented by the circle
`u ↦ e (u, w)`, `|u| = 1`, joined to `x` along any path of `S`.  If `e` is a plane chart of a
surface `K` and `S` is the complement of `K`, or of several surfaces of which `K` is one, these are
the meridians of `K`.

See more: standard notion (meridians of a surface in its complement)
Convention: the circle is run counterclockwise in the normal coordinate; there are no such elements if it does not lie in `S` or cannot be joined to `x`. -/
def meridianClasses (e : ℂ × E → X) (w : E) (S : Set X) (x : S) : Set (FundamentalGroup S x) :=
  {g | ∃ c : C(Circle, S), (∀ u, (c u : X) = e (u, w)) ∧ FundamentalGroup.RepresentsLoop g c}

end Published3
