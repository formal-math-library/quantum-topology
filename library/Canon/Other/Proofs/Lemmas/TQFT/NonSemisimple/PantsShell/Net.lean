import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.BallArc
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsArcs
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsShell.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A net in the shell for pants of opposite degrees

In the plane of the shell: a square flat in the chart, the middle arc along a lane, the leg to the
right sphere straight out of the upper side of the square, the leg to the left sphere leaving it
upwards and turning back below it, and the arcs to the large sphere, which follow a lane near the
small spheres and meet the large one at right angles. Every arc but the turning leg is monotone in
height, and near the spheres all follow their lanes or the radii. Outside the large sphere the two
outer arcs are joined by the image of an arc across the ball.

## Main definitions

* `Canon.PantsShell.netArc`, `Canon.PantsShell.netSquare`: the net in the plane `y = 0` of space.
* `Canon.PantsShell.shellArc`, `Canon.PantsShell.shellSquare`: the same in the shell.
* `Canon.PantsShell.capArc`, `Canon.PantsShell.ballCurve`: the arc outside, and in the ball.
-/

noncomputable section

open Set Function Complex
open scoped ContDiff

namespace Canon.PantsShell

/-- The height of the right sphere; that of the left one is its negative. -/
def sphereHeight : ℝ := Real.log (2 + √3)

/-- The lane of the middle arc. -/
def middleLane : ℝ := √3 / 3

/-- The lane of the tops of the two small spheres. -/
def legLane : ℝ := √3

/-- The lane of the two outer arcs at the small spheres. -/
def outerLane : ℝ := 3 * √3

/-- A point of the plane of the shell at a lane and a height. -/
def planePos (u w : ℝ) : ℂ := Real.exp w * laneDirection u

/-- A bounded function that is the identity on the unit interval. -/
def boundedId (x : ℝ) : ℝ :=
  x * (1 - Real.smoothTransition (x - 1)) * (1 - Real.smoothTransition (-x))

/-- The square, flat in lane and height. -/
def shellSquare (q : ℝ × ℝ) : ℂ :=
  planePos (19 / 10 - 3 / 10 * boundedId q.1) (-3 / 10 + 1 / 5 * boundedId q.2)

/-- The step from zero before `1 / 4` to one from `3 / 4` on. -/
def bend (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

/-- The distance from the axis of the arc from the right to the large sphere. -/
def outerHeight (t : ℝ) : ℝ :=
  3 * √3 * (2 + √3) / 14 +
    (24 * √3 / (95 - 32 * √3) - 3 * √3 * (2 + √3) / 14) * (2 * Real.sin (Real.pi * t / 6))

/-- The arc from the right to the large sphere: along a lane, then along the circle through the
images of the origin and of infinity. -/
def rightOuter (t : ℝ) : ℂ :=
  ((1 - bend t) * (-(13 * √3 / 9) * outerHeight t) +
    bend t * -√(25 / 9 - (outerHeight t - 4 / 3) ^ 2) : ℝ) + outerHeight t * I

/-- The lane of the leg to the left sphere. -/
def leftLane (t : ℝ) : ℝ :=
  17 / 10 - 1 / 4 * Real.smoothTransition (3 * t) +
    (legLane - 29 / 20) * Real.smoothTransition (4 * t - 8 / 3)

/-- The height of the leg to the left sphere, which has one maximum. -/
def leftHeight (t : ℝ) : ℝ := -1 / 10 + t - (9 / 10 + sphereHeight) * t ^ 2

/-- The six arcs of the round pants in the shell, without the one of the sum of the degrees. -/
def shellArc : Fin 6 → ℝ → ℂ :=
  ![fun t ↦ (starRingEnd ℂ (rightOuter (1 - t)))⁻¹,
    fun t ↦ planePos middleLane (-sphereHeight + 2 * sphereHeight * t),
    rightOuter, fun _ ↦ 0,
    fun t ↦ planePos (leftLane t) (leftHeight t),
    fun t ↦ planePos (9 / 5 + (legLane - 9 / 5) * bend t)
      (-1 / 10 + (sphereHeight + 1 / 10) * t)]

/-- The square in the plane `y = 0` of space. -/
def netSquare (q : ℝ × ℝ) : ℂ := ofShellSlice (shellSquare q)

/-- The arcs in the plane `y = 0` of space. -/
def netArc (i : Fin 6) (t : ℝ) : ℂ := ofShellSlice (shellArc i t)

/-- The angle of the arc across the ball, constant near its ends. -/
def capAngle (t : ℝ) : ℝ :=
  Real.pi - BallArc.halfAngle - (Real.pi - 2 * BallArc.halfAngle) * RoundPants.step t

/-- An arc across the unit ball with the ends of the orthogonal arc, along the radii near them. -/
def ballCurve (t : ℝ) : ℂ := (1 - RoundPants.bend t : ℝ) * exp (capAngle t * I)

/-- Its image outside the large sphere, under the inversion in that sphere after the scaling by
four. -/
def capArc (t : ℝ) : ℂ := (4 / (1 - RoundPants.bend t) : ℝ) * exp (capAngle t * I)

/-- The arc outside in the shell, from the end of the right outer arc to the start of the left
one. -/
def shellCap (t : ℝ) : ℂ := toShellSlice (capArc (1 - t))

end Canon.PantsShell

end
