/-
One-bridge braids in the solid torus and the knots of the 3-sphere that they give.
-/
import Canon.Braid.Band
import Canon.Export.FiniteType.FramedBraidClosure

/-!
# One-bridge braids

A knot in the solid torus `V = D² × S¹` is a one-bridge braid if it is isotopic to the union of
two arcs: one on the boundary torus, transverse to all meridian circles, and one, the bridge, in a
meridian disc.  With `w` the winding number, `b` the number of points of the first arc between
the ends of the bridge, and `t` the number of steps by which the first arc turns along the
meridian on its way once around `V`, such a knot is the closure around the core of `V` of the braid
`(σ_b ⋯ σ_1) (σ_{w-1} ⋯ σ_1)^t` on `w` strands.

## Main definitions

* `Published5.oneBridgeBraid w b t`: this braid.
* `Published5.IsOneBridgeBraidKnot w b t K`: the knot `K` of the 3-sphere is the one-bridge braid
  with parameters `w`, `b`, `t` in the standard solid torus.
-/

open scoped Manifold

namespace Published5

open Braid

/-- The braid `(σ_b ⋯ σ_2 σ_1) (σ_{w-1} ⋯ σ_2 σ_1)^t` on `w` strands whose closure in the solid
torus is the **one-bridge braid** with winding number `w`, bridge width `b` and twist number `t`.
The second factor turns the `w` strands, which lie side by side on the boundary torus, by `t`
steps around the solid torus; in the first factor one strand, the bridge, crosses `b` others.

See more: D. Gabai, 1-bridge braids in solid tori, Topology Appl. 37 (1990), 221–235
See more: J. Berge, The knots in D² × S¹ which have nontrivial Dehn surgeries that yield D² × S¹, Topology Appl. 38 (1991), 1–19
Convention: generators count from 0 in Lean, so σ_i is `σ (i - 1)`; the sources take 1 ≤ b ≤ w - 2; here b = 0 is allowed and gives the torus braids, and for b ≥ w - 1 the first factor is the product of all generators; t is any integer. -/
def oneBridgeBraid (w b : ℕ) (t : ℤ) : BraidGroup w :=
  descendingSegment w 0 b * dualGarside w ^ t

/-- The oriented knot `K` of the 3-sphere is the **one-bridge braid knot** with winding number `w`,
bridge width `b` and twist number `t`: the closure of the braid `oneBridgeBraid w b t` around an
unknotted axis, whose complement is the solid torus that contains the one-bridge braid.

See more: D. Gabai, 1-bridge braids in solid tori, Topology Appl. 37 (1990), 221–235
See more: J. Berge, The knots in D² × S¹ which have nontrivial Dehn surgeries that yield D² × S¹, Topology Appl. 38 (1991), 1–19
Convention: the description as a closed braid is the definition; the sources take 1 ≤ b ≤ w - 2, here b and t are arbitrary; knots are taken up to isotopy in the 3-sphere, oriented along the strands; a generator closes to a positive crossing, so b = 0 and t > 0 give right-handed torus knots. -/
def IsOneBridgeBraidKnot (w b : ℕ) (t : ℤ)
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) : Prop :=
  Export.IsBraidClosureThrough (oneBridgeBraid w b t) (fun _ => 0) K

end Published5
