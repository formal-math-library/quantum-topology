/-
Zeeman's twist spinning of knotted arcs in a half-space.
-/
import Canon.SurfaceKnot.Basic
import Canon.Knot.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Basic

/-!
# Twist spinning

Turning the upper half-space of `ℝ³` once about its boundary plane sweeps out `ℝ⁴`, and a properly
embedded arc sweeps out a sphere.  In twist spinning the knotted part of the arc, which lies in a
ball, is turned `m` times about the axis through its two ends while this happens.

## Main definitions

* `SurfaceKnot.TwistSpinArc`: an arc in the half-space, with its closing arc below the plane.
* `SurfaceKnot.IsTwistSpin`: the surface-knots obtained from an arc by `m`-twist spinning.
-/

open scoped Manifold ContDiff Topology
open Real Set

noncomputable section

namespace SurfaceKnot

/-- The centre `(0, 0, 2)` of the ball in which the arc is knotted. -/
def twistCentre : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 2]

/-- An arc prepared for twist spinning.  It is the part over `[0, π]` of a parametrised knot
`knot`, properly embedded in the half-space `z ≥ 0`; the rest of the knot closes it below the
boundary plane.  Over `(π/3, 2π/3)` the arc runs inside the open unit ball about `(0, 0, 2)`, from
the pole `(-1, 0, 2)` to the pole `(1, 0, 2)`, and here it may be knotted; everything else lies in
the plane `y = 0`, so that `knot` is the closure of the arc.  Near the poles the arc runs along
the axis of the ball and near its ends it is vertical, so that spinning gives a smooth surface.

See more: kamada-knot-invariants-derived p.10
See more: standard textbooks
Convention: the arc is parametrised, and the ball and its axis are fixed. -/
structure TwistSpinArc where
  /-- The arc followed by the closing arc. -/
  knot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
  /-- The arc is above the boundary plane except at its two ends. -/
  arc_pos : ∀ t ∈ Ioo 0 π, 0 < knot 0 t 2
  /-- The closing arc is below the boundary plane. -/
  closing_neg : ∀ t ∈ Ioo π (2 * π), knot 0 t 2 < 0
  /-- Near its ends the arc is vertical. -/
  vertical : ∀ e ∈ ({0, π} : Set ℝ), ∀ᶠ t in 𝓝 e, knot 0 t 0 = knot 0 e 0
  /-- The knotted part is inside the ball. -/
  mem_ball : ∀ t ∈ Ioo (π / 3) (2 * π / 3), knot 0 t ∈ Metric.ball twistCentre 1
  /-- The rest of the arc is outside the open ball. -/
  not_mem_ball : ∀ t ∈ Icc 0 π \ Ioo (π / 3) (2 * π / 3), knot 0 t ∉ Metric.ball twistCentre 1
  /-- Outside the knotted part the knot lies in the plane `y = 0`. -/
  planar : ∀ t ∈ Icc 0 (2 * π) \ Ioo (π / 3) (2 * π / 3), knot 0 t 1 = 0
  /-- The knotted part starts at one pole. -/
  pole_neg : knot 0 (π / 3) = !₂[-1, 0, 2]
  /-- The knotted part ends at the other pole. -/
  pole_pos : knot 0 (2 * π / 3) = !₂[1, 0, 2]
  /-- Near the poles the arc runs along the axis. -/
  axial : ∀ e ∈ ({π / 3, 2 * π / 3} : Set ℝ), ∀ᶠ t in 𝓝 e, knot 0 t 1 = 0 ∧ knot 0 t 2 = 2

/-- The rotation of `ℝ³` by the angle `φ` about the axis `y = 0, z = 2` of the ball. -/
def axisRotation (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, cos φ * p 1 - sin φ * (p 2 - 2), 2 + sin φ * p 1 + cos φ * (p 2 - 2)]

open Classical in
/-- The turn by the angle `φ` of what is inside the open ball, everything else staying fixed. -/
def ballTurn (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p ∈ Metric.ball twistCentre 1 then axisRotation φ p else p

/-- The position in `ℝ⁴` of the point `p` of the half-space after it has been turned by the angle
`φ` about the boundary plane. -/
def spinPoint (φ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 4) :=
  !₂[p 0, p 1, cos φ * p 2, sin φ * p 2]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] [CompactSpace M] [T2Space M]

/-- `K` is an `m`-twist spin of the arc `c`: its surface is swept out by the arc when the
half-space is turned once about its boundary plane while the knotted part of the arc makes `m`
turns about its axis, at constant speed.  This condition is on the surface only, so with `K` the
reverse `K.reverse` is a twist spin of `c` too.

See more: kamada-knot-invariants-derived p.10
See more: standard textbooks
Convention: the sense of the positive turn about the axis is fixed by `SurfaceKnot.axisRotation`; for a negative `m` the turns are in the other sense; the spin is taken without a preferred orientation, so a statement on an orientation-sensitive invariant says of which of the two twist spins it holds. -/
def IsTwistSpin (m : ℤ) (c : TwistSpinArc) (K : SurfaceKnot M) : Prop :=
  range K.toFun =
    (fun q : ℝ × ℝ => spinPoint q.1 (ballTurn ((m : ℝ) * q.1) (c.knot 0 q.2))) ''
      (univ ×ˢ Icc 0 π)

end SurfaceKnot
