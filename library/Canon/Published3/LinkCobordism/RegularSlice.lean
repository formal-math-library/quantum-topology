/-
Regular projections of the time slices of a link cobordism.
-/
import Canon.Diagram.Projection
import Canon.Knot.Cobordism
import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Data.Set.Card

/-!
# Regular projections of time slices

A link cobordism is a surface in `ℝ³ × [0, 1]`, and the second factor is thought of as the time. At
all but finitely many times the slice of a surface in general position is a link with a regular
projection to the plane, and these projections are the frames of a movie of the surface. The notions
here make sense for every slice, also for one that is no link or whose projection is not regular.

The tangent plane of the surface at a point is Mathlib's `tangentConeAt`.

## Main definitions

* `Published3.LinkCobordism.timeSlice S t`: the slice of the surface `S` at the time `t`.
* `Published3.LinkCobordism.IsTransverseCrossing S t x y`: the points `x` and `y` of the slice form
  a transverse crossing of its projection.
* `Published3.LinkCobordism.HasRegularProjectionOver S t U`: the slice has a regular projection over
  the region `U` of the plane.
-/

open scoped Manifold

namespace Published3.LinkCobordism

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
  (S : Knot.LinkCobordism L₀ L₁) (t : ℝ)

/-- The slice of a link cobordism `S` in `ℝ³ × [0, 1]` at the time `t`: the set of the points `x` of
`ℝ³` such that `(x, t)` lies on the surface.

See more: rasmussen-slice-genus p.9
Convention: every real number is a time; the slice is the first link up to the time `0` and the second one from the time `1` on. -/
def timeSlice : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (x, t) ∈ S.carrier}

/-- The tangent vectors of the slice at its point `x`: the vectors `v` of `ℝ³` such that `(v, 0)` is
tangent to the surface.  They form a line unless the tangent plane of the surface is horizontal. -/
def sliceTangent (x : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (v, (0 : ℝ)) ∈ tangentConeAt ℝ S.carrier (x, t)}

/-- The points `x` and `y` of the slice of `S` at the time `t` form a transverse crossing of the
vertical projection of the slice: they are different points over the same point of the plane, and
the tangent lines of the slice at `x` and at `y` are projected to two different lines of the plane.

See more: hass-lagarias-pippenger-complexity p.7
See more: hass-lagarias-pippenger-complexity p.8
Convention: the slices of a smooth surface take the place of the piecewise linear links of the source; the tangent line of a slice lies in the tangent plane of the surface, which at a crossing is not horizontal. -/
def IsTransverseCrossing (x y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  x ∈ timeSlice S t ∧ y ∈ timeSlice S t ∧ x ≠ y ∧ Diagram.vertProj x = Diagram.vertProj y ∧
    ∀ v ∈ sliceTangent S t x, ∀ w ∈ sliceTangent S t y, v ≠ 0 → w ≠ 0 →
      LinearIndependent ℝ ![Diagram.vertProj v, Diagram.vertProj w]

/-- Over the region `U` of the plane, the slice of the link cobordism `S` at the time `t` is a union
of curves with a regular vertical projection: the projected curves have no cusps, two different
points over the same point of `U` form a transverse crossing, and there are no triple points.

If it holds for the whole plane, the slice is a link with a regular projection.

See more: rasmussen-slice-genus p.9
See more: hass-lagarias-pippenger-complexity p.7
Convention: in the sources `U` is the whole plane; the links are smooth, not piecewise linear, so that there are finitely many double points by compactness; besides, the surface is asked to be nowhere horizontal along the slice, as surfaces in general position are where the slice is a link. -/
structure HasRegularProjectionOver (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  /-- Over `U` the surface is nowhere horizontal, so that the slice is a union of smooth curves. -/
  exists_ne_zero : ∀ x ∈ timeSlice S t, Diagram.vertProj x ∈ U →
    ∃ w ∈ tangentConeAt ℝ S.carrier (x, t), w.2 ≠ 0
  /-- The projected curves have no cusps: no tangent vector of the slice is vertical. -/
  vertProj_ne_zero : ∀ x ∈ timeSlice S t, Diagram.vertProj x ∈ U →
    ∀ v ∈ sliceTangent S t x, v ≠ 0 → Diagram.vertProj v ≠ 0
  /-- Different points over the same point of `U` form a transverse crossing. -/
  isTransverseCrossing : ∀ x ∈ timeSlice S t, ∀ y ∈ timeSlice S t, x ≠ y →
    Diagram.vertProj x = Diagram.vertProj y → Diagram.vertProj x ∈ U → IsTransverseCrossing S t x y
  /-- At most two points of the slice lie over a point of `U`. -/
  encard_le_two : ∀ p ∈ U, {x ∈ timeSlice S t | Diagram.vertProj x = p}.encard ≤ 2

end Published3.LinkCobordism
