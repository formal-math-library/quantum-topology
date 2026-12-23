/-
Artin's spinning and Zeeman's twist spinning of an arc of the half-space, as maps from the sphere.
-/
import Canon.SurfaceKnot.TwistSpin
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Spinning an arc

An arc `γ t`, `0 ≤ t ≤ π`, of the half-space `z ≥ 0` of `ℝ³` with its ends on the boundary plane
describes a sphere in `ℝ⁴` when the half-space is turned once about this plane.  In twist spinning
the part of the arc inside a ball is turned about the axis of the ball meanwhile.

The sphere is parametrised by polar coordinates: `(-cos t, sin t cos θ, sin t sin θ)` is the place
of the point `γ t` after the turn by the angle `θ`.

## Main definitions

* `Published2.Spinning.spun γ`: Artin's spinning.
* `Published2.Spinning.IsSpunKnot γ K`: the surface-knot `K` is the spun 2-knot of `γ`.
* `Published2.Spinning.twistSpun m γ`: Zeeman's spinning with `m` twists.
-/

open Real Metric

namespace Published2.Spinning

/-- **Artin's spinning**: the map from the sphere to `ℝ⁴` described by the arc `γ t`, `0 ≤ t ≤ π`,
when the half-space `z ≥ 0` is turned once about its boundary plane.  If `γ t = (x, y, z)`, the
point `(-cos t, sin t cos θ, sin t sin θ)` of the sphere goes to `(x, y, z cos θ, z sin θ)`.

Original citation: Artin, Zur Isotopie zweidimensionaler Flächen im R₄.
See more: standard notion (Friedman, Knot spinning, arXiv:math/0410606, §3.1 (after Artin, 1925))
Convention: the ends of the arc are on the boundary plane `z = 0`; for other arcs the map takes the poles to the ends of the arc and is not continuous. -/
noncomputable def spun (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 4) :=
  SurfaceKnot.spinPoint (Complex.arg ⟨p.1 1, p.1 2⟩) (γ (arccos (-p.1 0)))

/-- The surface-knot `K` is the **spun 2-knot** of the arc `γ`: its embedding is the spinning map of
`γ`, and the sphere has its usual orientation.

Original citation: Artin, Zur Isotopie zweidimensionaler Flächen im R₄.
See more: standard notion (Friedman, Knot spinning, arXiv:math/0410606, §3.1 (after Artin, 1925))
Convention: with this orientation the direction of the turn and that of the arc, in this order, make a positive frame. -/
structure IsSpunKnot (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (K : SurfaceKnot (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) : Prop where
  /-- The embedding is the spinning map. -/
  toFun_eq : K.toFun = spun γ
  /-- The sphere is oriented as the boundary of the ball. -/
  orientation_eq : K.orientation = Manifold.sphereOrientation 2

/-- **Zeeman's twist spinning**: the map from the sphere to `ℝ⁴` described by the arc `γ t`,
`0 ≤ t ≤ π`, when the half-space `z ≥ 0` is turned once about its boundary plane while the part of
the arc inside the ball of radius one about `(0, 0, 2)` makes `m` turns about the axis of the ball
parallel to the first coordinate.

See more: standard notion (Zeeman, Twisting spun knots)
See more: kamada-knot-invariants-derived p.10
Convention: for `m > 0` the ball turns from the second axis towards the third, while the half-space turns from the third towards the fourth; both have constant speed. The ends of the arc are on the boundary plane, and the arc meets the boundary of the ball at the ends of the axis only. -/
noncomputable def twistSpun (m : ℤ) (γ : ℝ → EuclideanSpace ℝ (Fin 3))
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 4) :=
  let θ := Complex.arg ⟨p.1 1, p.1 2⟩
  SurfaceKnot.spinPoint θ (SurfaceKnot.ballTurn (m * θ) (γ (arccos (-p.1 0))))

end Published2.Spinning
