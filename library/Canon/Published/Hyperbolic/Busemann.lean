/-
Busemann functions, horospheres and horoballs of hyperbolic space.
-/
import Canon.Published.Hyperbolic.SphereAtInfinity

/-!
# Busemann functions and horoballs

The distance of a point `x` of hyperbolic space from a point at infinity is infinite, but the
difference of the distances of `x` and `o` from it is not: it is the value at `x` of the Busemann
function that vanishes at `o`. Its level sets are the horospheres and its sublevel sets the
horoballs at this point at infinity.

## Main definitions

* `Published.Hyperbolic.busemann p o`: the Busemann function of the point `p` at infinity that
  vanishes at the point `o`.
* `Published.Hyperbolic.horosphere p o`, `Published.Hyperbolic.horoball p o`: the horosphere at `p`
  through `o`, and the horoball that it bounds.
-/

noncomputable section

open Filter Hyperbolic

namespace Published.Hyperbolic

variable {n : ℕ}

/-- The Busemann function of the point `p` at infinity, normalised to be zero at the point `o` of
hyperbolic space: its value at `x` is the limit of `d(x, y) - d(o, y)` as the point `y` of
hyperbolic space tends to `p`. The limit exists for all `x` and `o`.

See more: standard textbooks
Convention: it decreases along the rays that end in `p`; some authors take the opposite sign. -/
def busemann (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o x : HalfSpaceModel n) : ℝ :=
  limUnder (nhdsAtInfinity p) fun y => dist x y - dist o y

/-- The horosphere at the point `p` at infinity through the point `o` of hyperbolic space: the limit
of the spheres through `o` whose centres tend to `p`. It is the set of the points `x` whose distance
from `p`, compared with that of `o`, is the same.

See more: thurston-gt3m-notes p.48 ; purcell-hyperbolic-knot-theory p.51 -/
def horosphere (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o : HalfSpaceModel n) :
    Set (HalfSpaceModel n) :=
  {x | busemann p o x = 0}

/-- The horoball at the point `p` at infinity that is bounded by the horosphere through the point
`o` of hyperbolic space: the set of the points that are nearer to `p` than `o`.

See more: thurston-gt3m-notes p.49 ; purcell-hyperbolic-knot-theory p.51
Convention: horoballs are open. -/
def horoball (p : OnePoint (EuclideanSpace ℝ (Fin n))) (o : HalfSpaceModel n) :
    Set (HalfSpaceModel n) :=
  {x | busemann p o x < 0}

end Published.Hyperbolic

end
