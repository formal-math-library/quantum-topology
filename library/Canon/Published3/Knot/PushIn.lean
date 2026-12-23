/-
Surfaces in Euclidean 3-space pushed radially into the 4-ball.
-/
import Canon.Knot.Basic
import Canon.Knot.Stereographic
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.TangentCone.Basic

/-!
# Pushing a surface into the 4-ball

A surface in `ℝ³ ⊂ S³ = ∂B⁴` becomes a properly embedded surface in the 4-ball when its interior is
moved inwards along the radii, while its boundary stays in the sphere.  The surface sweeps out a
3-dimensional set on its way, the trace of the push.  The ball cut along the trace is the piece from
which the double cover of the ball branched along the pushed surface is assembled: the cover is made
of two copies of it.

## Main definitions

* `Published3.Push L F`: the pushes into the ball of the surface `F` with boundary the link `L`.
* `Published3.pushIn P`: the surface pushed into the ball.
* `Published3.pushTrace P`: the trace of the push.
* `Published3.cutBall P`: the closed unit ball without this trace.
-/

open scoped Manifold ContDiff

namespace Published3

/-- A **push of the surface `F` into the 4-ball**.  The surface lies in `ℝ³ ⊂ S³ = ∂B⁴`, and its
boundary is the link `L`.  The push moves the interior of `F` along the radii into the interior of
the ball, and the boundary stays where it is.  It is given by the depth to which the points move.

See more: kindred-geometric-flyping p.8
Convention: `ℝ³` lies in `S³` by the inverse stereographic projection `Knot.stereoInv`; the push is along the radii, and two pushes of `F` are joined by pushes; used for a spanning surface `F` of `L`. -/
structure Push {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (F : Set (EuclideanSpace ℝ (Fin 3))) where
  /-- The depth to which a point is moved. -/
  depth : EuclideanSpace ℝ (Fin 3) → ℝ
  /-- The depth is smooth. -/
  contDiff_depth : ContDiff ℝ ∞ depth
  /-- The boundary stays in the sphere. -/
  depth_eq_zero : ∀ p ∈ L.carrier, depth p = 0
  /-- The interior goes into the interior of the ball, and it stays off the centre. -/
  depth_mem_Ioo : ∀ p ∈ F \ L.carrier, depth p ∈ Set.Ioo 0 1
  /-- The pushed surface leaves the sphere transversely: in every direction from the link into the
  surface that is not tangent to the link, the depth has a positive derivative. -/
  fderiv_depth_pos : ∀ i t, ∀ w ∈ posTangentConeAt F (L i t), (∀ c : ℝ, w ≠ c • deriv (L i) t) →
    0 < fderiv ℝ depth (L i t) w

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))}

/-- The surface `F ⊂ ℝ³ ⊂ S³ = ∂B⁴` **pushed into the 4-ball** by the push `P`: each point `x` of
`F` is moved to the distance `1 - P.depth x` from the centre, on the same radius.

See more: kindred-geometric-flyping p.8
Convention: `ℝ³` lies in `S³` by the inverse stereographic projection `Knot.stereoInv`, and the push is along the radii; the depth is `0` on the boundary of `F` and lies between `0` and `1` on the rest of `F`. -/
noncomputable def pushIn (P : Push L F) : Set (EuclideanSpace ℝ (Fin 4)) :=
  (fun x => (1 - P.depth x) • (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))) '' F

/-- The **trace of the push** `P` of the surface `F ⊂ ℝ³ ⊂ S³` into the 4-ball: the union of the
positions which `F` takes at the times `0 ≤ t ≤ 1`, while it is pushed from the boundary sphere to
its place `pushIn P` in the ball.

See more: standard notion (Boden–Chrisman–Karimi, The Gordon-Litherland pairing for links in thickened
surfaces, arXiv:2107.00426, Section 6.2 (after Akbulut–Kirby, 1980))
Convention: at the time `t` every point has covered the part `t` of its way. -/
def pushTrace (P : Push L F) : Set (EuclideanSpace ℝ (Fin 4)) :=
  ⋃ t ∈ Set.Icc (0 : ℝ) 1,
    (fun x => (1 - t * P.depth x) • (Knot.stereoInv x : EuclideanSpace ℝ (Fin 4))) '' F

/-- The **4-ball cut along the trace** of the push `P` of the surface `F ⊂ ℝ³ ⊂ S³`: the points of
the closed unit ball that `F` does not meet on its way.  Two copies of this set make up the double
cover of the ball branched along `pushIn P`, away from the preimage of the trace.

See more: standard notion (Boden–Chrisman–Karimi, The Gordon-Litherland pairing for links in thickened
surfaces, arXiv:2107.00426, Section 6.2 (after Akbulut–Kirby, 1980))
Convention: the trace is removed, and no copies of it are added on its two sides. -/
def cutBall (P : Push L F) : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.closedBall 0 1 \ pushTrace P

end Published3
