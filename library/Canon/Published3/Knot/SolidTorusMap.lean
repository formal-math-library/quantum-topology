/-
The solid tori of a tubular neighbourhood of a link, on the standard solid torus.
-/
import Canon.Knot.Tube

/-!
# Parametrised tubular neighbourhoods

A tube `T : Knot.Tube L` of a link in a 3-manifold parametrises the solid torus around the `i`-th
component by `ℝ × ℂ`, with period `2π` in the first variable.  Here the solid torus is read on
the standard solid torus `S¹ × D²`.

## Main definitions

* `Published3.solidTorusMap T i`: the embedding `(e^{it}, w) ↦ T i (t, w)` of `S¹ × D²` onto the
  closed tubular neighbourhood of the `i`-th component.
-/

open scoped Manifold

namespace Published3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The closed tubular neighbourhood of the `i`-th component of the link `L`, for the tube `T`, as a
map of the standard solid torus `S¹ × D²` into the 3-manifold `M`: the point `(e^{it}, w)`, with `w`
in the closed unit disc, goes to `T i (t, w)`.  The core circle `S¹ × {0}` runs along the component.

See more: purcell-hyperbolic-knot-theory p.14
Convention: the circle factor comes first and runs in the direction of the component; any link in any 3-manifold, the source's case being a knot in the 3-sphere. -/
noncomputable def solidTorusMap (T : Knot.Tube L) (i : Fin n)
    (p : Circle × Metric.closedBall (0 : ℂ) 1) : M :=
  T i (Complex.arg (p.1 : ℂ), (p.2 : ℂ))

end Published3
