import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Set.Defs

/-!
# Boundary values on the circle

A boundary value on the circle `ℝ/ℤ` is a finite set of points with an object at each of them.

## Main definitions

* `Published5.StringNet.CircleValue`: a boundary value on the circle.
-/

open Set

universe u

namespace Published5.StringNet

/-- A boundary value on the circle `ℝ/ℤ`: a finite set of points with an object at each of them,
listed by the representatives of the points in `[0, 1)`.

See more: kirillov-string-net-turaev-viro p.16
See more: kirillov-string-net-turaev-viro p.17
Convention: the 1-manifold is the circle ℝ/ℤ, its points are written as the numbers `x` with `0 ≤ x < 1`, and a finite subset is listed in increasing order. -/
@[ext]
structure CircleValue (C : Type u) where
  /-- The points, as numbers in `[0, 1)`, with their objects. -/
  points : List (ℝ × C)
  /-- They are listed in increasing order. -/
  pairwise : points.Pairwise fun x y => x.1 < y.1
  /-- They lie in `[0, 1)`. -/
  mem : ∀ x ∈ points, x.1 ∈ Ico (0 : ℝ) 1

end Published5.StringNet
