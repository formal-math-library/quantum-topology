/-
The boundary torus of the solid torus, its longitudes and its meridians.
-/
import Canon.Knot.Peripheral

/-!
# The boundary torus of the solid torus

The solid torus is the product `S¹ × D²` of the unit circle and the closed unit disc of the complex
plane.  Its boundary is the torus `S¹ × ∂D² = S¹ × S¹`.  On this torus the product structure gives
two families of closed curves: the longitudes `S¹ × {u}`, which run once along the solid torus, and
the meridians `{z} × ∂D²`, which bound the discs `{z} × D²`.  For a solid torus embedded in a
3-manifold by `ν`, the curves are carried over by `ν ∘ boundaryMap`.

## Main definitions

* `Published2.SolidTorus.boundaryMap`: the inclusion of the boundary torus.
* `Published2.SolidTorus.longitude u`, `Published2.SolidTorus.meridian z`: the longitude through
  the point `u` of the circle `∂D²` and the meridian over the point `z` of the circle `S¹`.
-/

namespace Published2.SolidTorus

/-- The **boundary torus of the solid torus**: the map `(z, u) ↦ (z, u)` from the torus `S¹ × S¹`
to the solid torus `S¹ × D²`, which identifies the torus with the boundary `S¹ × ∂D²`.

See more: kegel-legendrian-knot-complement p.4
See more: kronheimer-mrowka-dehn-surgery-fundamental p.4
Convention: the solid torus is `S¹ × D²`, circle first, with `D²` the closed unit disc of `ℂ`. -/
def boundaryMap : C(Circle × Circle, Circle × Metric.closedBall (0 : ℂ) 1) :=
  Knot.torusInclusion

/-- The **longitude** `S¹ × {u}` of the solid torus `S¹ × D²` through the point `u` of the circle
`∂D²`, as the closed curve `z ↦ (z, u)` on the boundary torus `S¹ × ∂D²`.

See more: kronheimer-mrowka-dehn-surgery-fundamental p.4
Convention: the longitude is that of the product structure; carried over by an embedding of the solid torus it need not be null-homologous in the complement. -/
def longitude (u : Circle) : C(Circle, Circle × Circle) where
  toFun z := (z, u)

/-- The **meridian** `{z} × ∂D²` of the solid torus `S¹ × D²` over the point `z` of the circle
`S¹`, as the closed curve `u ↦ (z, u)` on the boundary torus `S¹ × ∂D²`.  It bounds the disc
`{z} × D²`.

See more: kegel-legendrian-knot-complement p.4
See more: kronheimer-mrowka-dehn-surgery-fundamental p.4
Convention: the meridian may lie over any point of `S¹`, as on the first page; the second takes the base point. -/
def meridian (z : Circle) : C(Circle, Circle × Circle) where
  toFun u := (z, u)

end Published2.SolidTorus
