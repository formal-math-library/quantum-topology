import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Full twists in a vertical cylinder

Turning the inside of the cylinder over the horizontal unit disc by whole turns, smoothly in the
height, gives a map of space that is smooth away from the wall of the cylinder.
-/

noncomputable section

open Real

namespace Canon

/-- Rotation of space about the vertical axis by the angle `θ`, anticlockwise seen from above. -/
def rotateVertical (θ : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : (EuclideanSpace ℝ (Fin 3)) :=
  !₂[cos θ * p 0 - sin θ * p 1, sin θ * p 0 + cos θ * p 1, p 2]

/-- The cylindrical wall of radius one and height two around the unit disc in the horizontal
plane; it contains the unit circle of that plane. -/
def twistWall : Set (EuclideanSpace ℝ (Fin 3)) := {p | p 0 ^ 2 + p 1 ^ 2 = 1 ∧ |p 2| ≤ 1}

/-- `k` full twists of the strands in the vertical cylinder over the open unit disc: the angle of
rotation grows from `0` at height `-1` to `2πk` at height `1`, and outside the cylinder nothing
moves.

-/
def fullTwist (k : ℤ) (p : EuclideanSpace ℝ (Fin 3)) : (EuclideanSpace ℝ (Fin 3)) :=
  if p 0 ^ 2 + p 1 ^ 2 < 1 then rotateVertical (2 * π * k * smoothTransition ((p 2 + 1) / 2)) p
  else p

end Canon
