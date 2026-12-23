import Canon.Braid.Homological.PuncturedDisc

/-!
# Homeomorphisms between discs with marked points

A braid, as a mapping class of the disc with `n` marked points, is represented by a homeomorphism
of the disc that fixes the boundary pointwise and preserves the set of marked points. To compare
the braid groups for two sets of marked points one needs the homeomorphisms that carry one set
onto the other.

## Main definitions

* `Published3.IsMarkedDiscMap P Q h`: the homeomorphism `h` of the disc carries the marked points
  `P` onto the marked points `Q` and fixes the boundary.
-/

namespace Published3

open Braid Metric

/-- The self-homeomorphism `h` of the closed unit disc is a **map of marked discs** from the set
`P` of marked interior points to the set `Q`: it fixes every point of the boundary circle, and
`h P = Q`, that is, a point `z` belongs to `P` exactly when `h z` belongs to `Q`. For `Q = P` these
homeomorphisms represent the elements of the mapping class group of the disc with the marked
points `P`, which is the braid group.

See more: bigelow-braid-groups-linear p.1
Convention: the disc is the closed unit disc centred at the origin; the source has the case `Q = P`. -/
def IsMarkedDiscMap (P Q : Finset (ball (0 : ℂ) 1))
    (h : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1) : Prop :=
  (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → h z = z) ∧
    ∀ z : closedBall (0 : ℂ) 1, (h z : ℂ) ∈ punctures Q ↔ (z : ℂ) ∈ punctures P

end Published3
