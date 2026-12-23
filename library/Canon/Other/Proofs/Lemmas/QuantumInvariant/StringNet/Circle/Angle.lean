import Canon.Other.Proofs.QuantumInvariant.StringNet.Annulus
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The points of a boundary value in their order on the circle

The circle is cut just before parameter one: a point gets its angle in `[0, 2π)`, and the points
of a boundary value are listed by increasing angle.
-/

open Set
open scoped Real

noncomputable section

namespace Canon.StringNet

universe u

/-- The angle of a point of the circle in `[0, 2π)`. -/
def circleAngle (z : Circle) : ℝ :=
  toIcoMod Real.two_pi_pos 0 (Complex.arg z)

/-- The angle lies in `[0, 2π)`. -/
theorem circleAngle_mem (z : Circle) : circleAngle z ∈ Ico 0 (2 * π) := by
  have h := toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (Complex.arg z)
  rwa [zero_add] at h

/-- The point with a given angle. -/
theorem exp_circleAngle (z : Circle) : Complex.exp (circleAngle z * Complex.I) = z := by
  rw [← Circle.coe_exp, circleAngle, toIcoMod, Function.Periodic.sub_zsmul_eq Circle.periodic_exp,
      Circle.exp_arg]

/-- Different points have different angles. -/
theorem circleAngle_injective : Function.Injective circleAngle := fun a b h =>
  Circle.ext (by rw [← exp_circleAngle a, ← exp_circleAngle b, h])

variable {C : Type u} (V : BoundaryValue Circle C)

/-- The numbering of the points of a boundary value by increasing angle. -/
def angleOrder : Equiv.Perm (Fin V.size) :=
  Tuple.sort fun x => circleAngle (V.point x)

/-- The angle of the point at a place in this order. -/
def angleAt (i : Fin V.size) : ℝ :=
  circleAngle (V.point (angleOrder V i))

/-- The angles increase along the order. -/
theorem angleAt_strictMono : StrictMono (angleAt V) :=
  (Tuple.monotone_sort fun x => circleAngle (V.point x)).strictMono_of_injective
    ((circleAngle_injective.comp V.point_injective).comp (angleOrder V).injective)

/-- The angles lie in `[0, 2π)`. -/
theorem angleAt_mem (i : Fin V.size) : angleAt V i ∈ Ico 0 (2 * π) :=
  circleAngle_mem _

/-- The point at a place in the order. -/
theorem exp_angleAt (i : Fin V.size) :
    Complex.exp (angleAt V i * Complex.I) = V.point (angleOrder V i) :=
  exp_circleAngle _

end Canon.StringNet
