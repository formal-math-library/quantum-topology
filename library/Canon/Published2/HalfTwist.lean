/-
Half twists of the plane that exchange two discs.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Half twists that exchange two discs

Two equal discs in the plane can change places: the line through their centres makes half a turn
about its midpoint, and the discs move along with it without turning themselves.  Such a motion of
the discs extends to an isotopy of the plane with support in a larger disc.  The homeomorphism at
the end of the isotopy is a half twist.

If the two discs are holes of a planar surface, the half twist is the braiding of these holes; if
they are points, it is the half twist that exchanges two marked points.

## Main definitions

* `Published2.HalfTwist.IsExchange c v r R s H`: the isotopy `H` exchanges the discs of radius `r`
  about `c + v` and `c - v` by half a turn with the sense `s`.
* `Published2.HalfTwist.IsHalfTwist c v r R s F`: the homeomorphism `F` is a half twist that
  exchanges these discs.
-/

open Set

namespace Published2.HalfTwist

/-- The isotopy `H` of the plane *exchanges by half a turn* the closed discs of radius `r` about the
points `c + v` and `c - v`, inside the disc of radius `R` about `c`.

At the time `t` the two centres have turned about `c` by the angle `s π t`, where the sign `s` is
the sense of the turn.  The discs are moved by translations, so each keeps its directions.  All
points outside the disc of radius `R` stay fixed.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Margalit and McCammond, Geometric presentations for the pure braid group,
arXiv:math/0603204, Definition 1.1; Lentner, Mierach, Schweigert and Sommerhäuser, Hochschild
Cohomology, Modular Tensor Categories, and Mapping Class Groups I, arXiv:2003.06527)
Convention: for `s = 1` the turn is counterclockwise; for `r = 0` the discs are points; the time runs from `0` to `1`. -/
structure IsExchange (c v : ℂ) (r R : ℝ) (s : ℤˣ) (H : unitInterval → ℂ ≃ₜ ℂ) : Prop where
  /-- The centres of the discs are two points. -/
  ne_zero : v ≠ 0
  /-- The radius of the discs is not negative. -/
  radius_nonneg : 0 ≤ r
  /-- The homeomorphisms depend continuously on the time. -/
  continuous : Continuous fun p : unitInterval × ℂ => H p.1 p.2
  /-- The isotopy starts at the identity. -/
  apply_zero : ∀ z, H 0 z = z
  /-- The disc about `c + v` moves along a half-circle about `c`. -/
  apply_add : ∀ t, ∀ z ∈ Metric.closedBall 0 r,
    H t (c + v + z) = c + Circle.exp (s * Real.pi * t) * v + z
  /-- The disc about `c - v` moves along the opposite half-circle. -/
  apply_sub : ∀ t, ∀ z ∈ Metric.closedBall 0 r,
    H t (c - v + z) = c - Circle.exp (s * Real.pi * t) * v + z
  /-- The points outside the large disc stay fixed. -/
  apply_eq_self : ∀ t, ∀ z ∉ Metric.ball c R, H t z = z

/-- The homeomorphism `F` of the plane is a *half twist* that exchanges the closed discs of radius
`r` about the points `c + v` and `c - v`, inside the disc of radius `R` about `c`, with the sense
`s`: it is the end of an isotopy that exchanges them by half a turn.

See more: lyubashenko-invariants-mcg p.42 ; bakalov-kirillov-lego-teichmuller-game p.13
Convention: the half twist is a homeomorphism of the whole plane, given up to isotopy; it braids the two holes if the discs are removed; for `s = 1` the turn is counterclockwise. -/
def IsHalfTwist (c v : ℂ) (r R : ℝ) (s : ℤˣ) (F : ℂ ≃ₜ ℂ) : Prop :=
  ∃ H, IsExchange c v r R s H ∧ H 1 = F

end Published2.HalfTwist
