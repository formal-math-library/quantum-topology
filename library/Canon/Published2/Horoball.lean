/-
Horoballs of hyperbolic 3-space.
-/
import Canon.Hyperbolic.CuspCompactification

/-!
# Horoballs

The points at infinity of hyperbolic 3-space are the points of `ℂ ∪ {∞}`. A horosphere about `∞`
is a horizontal plane of the upper half-space, and a horosphere about another point at infinity is
the image of such a plane under an isometry. The region inside a horosphere is a horoball: the
points above a horizontal plane, or the inside of a Euclidean sphere that touches the boundary
plane `ℂ` at the centre of the horosphere.

## Main definitions

* `Published2.Horoball.IsHoroball x B`: the set `B` is an open horoball about `x`.
* `Published2.Horoball.IsClosedHoroball x B`: the set `B` is a closed horoball about `x`.
-/

open Hyperbolic
open scoped MatrixGroups OnePoint

namespace Published2.Horoball

/-- The set `B` of points of hyperbolic 3-space is an **open horoball** about the point `x` at
infinity: it is the image, under a Möbius transformation that carries `∞` to `x`, of the set of the
points of height greater than one. As the dilations `(z, t) ↦ (c z, c t)` fix `∞`, every other
height gives the same sets.

See more: purcell-hyperbolic-knot-theory p.51 ; thurston-gt3m-notes p.49
Convention: the horosphere that bounds the horoball is left out, and `IsClosedHoroball` includes it; only orientation-preserving isometries carry `∞` to `x`, the others giving the same sets. -/
def IsHoroball (x : OnePoint ℂ) (B : Set UpperHalfSpace) : Prop :=
  ∃ g : SL(2, ℂ), moebiusAtInfinity g ∞ = x ∧ B = horoball g

/-- The set `B` of points of hyperbolic 3-space is a **closed horoball** about the point `x` at
infinity: it is the image, under a Möbius transformation that carries `∞` to `x`, of the set of the
points of height at least one. It is an open horoball together with the horosphere that bounds it.

See more: purcell-hyperbolic-knot-theory p.51 ; thurston-gt3m-notes p.49
Convention: the horosphere that bounds the horoball is included; its point at infinity `x` is not, as it is no point of hyperbolic space. -/
def IsClosedHoroball (x : OnePoint ℂ) (B : Set UpperHalfSpace) : Prop :=
  ∃ g : SL(2, ℂ), moebiusAtInfinity g ∞ = x ∧ B = closedHoroball g

end Published2.Horoball
