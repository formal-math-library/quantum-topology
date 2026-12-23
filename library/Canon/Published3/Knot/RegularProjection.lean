/-
Regular projections of links in Euclidean 3-space to the horizontal plane.
-/
import Canon.Diagram.Projection
import Canon.Published2.LinkProjection.Crossings
import Mathlib.Data.Set.Card

/-!
# Regular projections of links

A link in `ℝ³` is drawn in the plane by projecting it along the vertical direction.  The drawing is
useful when the projection is regular: the projected curves are immersed, and they meet only in
finitely many transverse double points.

## Main definitions

* `Published3.LinkProjection.shadow L i`: the projection of the `i`-th component of the link `L`, a
  closed curve in the plane.
* `Published3.LinkProjection.multiplePoints L`: the crossing points of the projection, over which
  the link has several points.
* `Published3.LinkProjection.IsDoublePoint L p`: the link has exactly two points over `p`.
* `Published3.LinkProjection.IsRegular L`: the projection of the link is regular.
-/

open scoped Manifold

namespace Published3.LinkProjection

variable {n : ℕ}
  (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The shadow of the `i`-th component of a link `L` in `ℝ³`: its orthogonal projection to the plane
`z = 0`, which is the closed plane curve `t ↦ (x(t), y(t))` if the component is
`t ↦ (x(t), y(t), z(t))`.

See more: hass-lagarias-pippenger-complexity p.7
Convention: the plane is `z = 0`, with the coordinates `x` and `y`, and a point of it is written as a pair; the curve keeps the parameter of the component. -/
def shadow (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Diagram.vertProj (L i t)

/-- The points of the link `L` that lie over the point `p` of the plane. -/
def pointsOver (p : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ L.carrier | Diagram.vertProj x = p}

/-- The multiple points of the projection of a link `L` in `ℝ³` to the plane `z = 0`: the points of
the plane to which at least two points of the link are projected.

See more: hass-lagarias-pippenger-complexity p.7 -/
abbrev multiplePoints : Set (EuclideanSpace ℝ (Fin 2)) :=
  Published2.LinkProjection.crossings Diagram.vertProj L.carrier

/-- The point `p` of the plane is a double point of the projection of the link `L`: exactly two
points of the link are projected to it.

See more: hass-lagarias-pippenger-complexity p.7
See more: hass-lagarias-pippenger-complexity p.8 -/
def IsDoublePoint (p : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (pointsOver L p).encard = 2

/-- The link `L` in `ℝ³` has a regular projection to the plane `z = 0`: the projection has only
finitely many multiple points, each of them is a double point, and the two branches cross there
transversely, that is, their velocities in the plane are linearly independent.  The projected
curves have no cusps: their velocity vanishes nowhere.

See more: hass-lagarias-pippenger-complexity p.7
See more: hass-lagarias-pippenger-complexity p.8
See more: khovanov-functor-valued-tangles p.27
Convention: links are smooth here, so the projected curves are asked to have no cusps, a condition that has no counterpart for the polygonal links of the first source. -/
def IsRegular : Prop :=
  (∀ i t, deriv (shadow L i) t ≠ 0) ∧ (multiplePoints L).Finite ∧
    ∀ p ∈ multiplePoints L, IsDoublePoint L p ∧
      ∀ i j s t, shadow L i s = p → shadow L j t = p → L i s ≠ L j t →
        LinearIndependent ℝ ![deriv (shadow L i) s, deriv (shadow L j) t]

end Published3.LinkProjection
