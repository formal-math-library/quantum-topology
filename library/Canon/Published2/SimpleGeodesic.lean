import Canon.Published2.HyperbolicAxis
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Simple closed geodesics of a quotient of the hyperbolic plane

A hyperbolic element of a group `Γ` of isometries of the upper half-plane moves the points of its
axis along the axis, which therefore lies over a closed geodesic of the quotient by `Γ`. This file
reads on the axes when the closed geodesic is simple, and when it avoids a geodesic between two
points of the boundary, for instance between two cusps.

## Main definitions

* `Published2.SimpleGeodesic.AxesCross g h`: the axes of `g` and `h` cross.
* `Published2.SimpleGeodesic.IsSimple Γ g`: the closed geodesic of `g` is simple.
* `Published2.SimpleGeodesic.line p q`: the geodesic with the end points `p` and `q`.
* `Published2.SimpleGeodesic.AvoidsArc Γ g p q`: the closed geodesic of `g` avoids the image of the
  geodesic with the end points `p` and `q`.
-/

open UpperHalfPlane Matrix OnePoint

namespace Published2.SimpleGeodesic

open HyperbolicAxis

/-- The axes of two hyperbolic matrices *cross*: they are different geodesics with a common point.

See more: standard textbooks -/
def AxesCross (g h : GL (Fin 2) ℝ) : Prop :=
  axis g ≠ axis h ∧ (axis g ∩ axis h).Nonempty

/-- The matrix `g` is a hyperbolic element of the group `Γ` whose closed geodesic in the quotient of
the upper half-plane by `Γ` is *simple*, that is, without self-intersections: no translate of its
axis by an element of `Γ` crosses the axis.

See more: standard textbooks
Convention: the geodesic is taken as a set of points, so `g` need not generate the stabiliser of its axis; the source has a discrete group without torsion, for which the quotient is a surface. -/
def IsSimple (Γ : Subgroup (GL (Fin 2) ℝ)) (g : GL (Fin 2) ℝ) : Prop :=
  g ∈ Γ ∧ g.IsHyperbolic ∧ ∀ γ ∈ Γ, ¬ AxesCross g (γ * g * γ⁻¹)

/-- The geodesic of the upper half-plane with the end points `p` and `q` on the boundary `ℝ ∪ {∞}`:
the half-circle from `x` to `y` for real numbers `x` and `y`, and the vertical line at `x` for the
end points `x` and `∞`.

See more: standard textbooks
Convention: the geodesic is a set of points, without a direction; it is empty if the end points are equal. -/
def line : OnePoint ℝ → OnePoint ℝ → Set ℍ
  | OnePoint.some x, OnePoint.some y => {z | Complex.normSq z - (x + y) * z.re + x * y = 0}
  | OnePoint.some x, ∞ => {z | z.re = x}
  | ∞, OnePoint.some x => {z | z.re = x}
  | ∞, ∞ => ∅

/-- In the quotient of the upper half-plane by the group `Γ`, the closed geodesic of the hyperbolic
element `g` of `Γ` is disjoint from the arc below the geodesic with the end points `p` and `q`. If
these are cusps of `Γ`, the arc joins two punctures of the quotient.

See more: standard textbooks
Convention: read upstairs: no translate of the axis of `g` by an element of `Γ` meets the geodesic. -/
def AvoidsArc (Γ : Subgroup (GL (Fin 2) ℝ)) (g : GL (Fin 2) ℝ) (p q : OnePoint ℝ) : Prop :=
  ∀ γ ∈ Γ, Disjoint (axis (γ * g * γ⁻¹)) (line p q)

end Published2.SimpleGeodesic
