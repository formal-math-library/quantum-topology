/-
The standard orientations of the unit circle and of the torus `Circle × Circle`.
-/
import Canon.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.CircleVelocity

/-!
# The oriented circle and the oriented torus

Mathlib's unit circle `Circle` is a manifold modelled on `EuclideanSpace ℝ (Fin 1)`, and the torus
`Circle × Circle` is a surface modelled on the product of two copies of that line.  This file
gives them their standard orientations.

The charts of the circle are stereographic projections followed by a linear identification whose
sign is not specified, so the orientation cannot be read off from a chart.  Instead it is
defined by the velocity of the rotation `t ↦ x * exp (i t)`, which is a nowhere vanishing
continuous vector field.

## Main definitions

* `Surface.circleTangent x`: the velocity at `x` of the counterclockwise rotation of the
  circle, a tangent vector of the circle at `x`.
* `Surface.circleOrientation`: the counterclockwise orientation of the circle.
* `Surface.torusOrientation`: the product orientation of the torus `Circle × Circle`.
-/

open scoped Manifold
open Module

noncomputable section

namespace Surface

/-- The velocity at the point `x` of the unit circle of the curve `t ↦ x * exp (i t)`, which
passes through `x` at time `0` and runs counterclockwise. -/
def circleTangent (x : Circle) : TangentSpace (𝓡 1) x :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => x * Circle.exp t) 0 (1 : ℝ)

/-- At the point `exp (i s)` the vector `circleTangent` is the velocity of `t ↦ exp (i t)` at
time `s`. -/
theorem circleTangent_exp (s : ℝ) :
    (circleTangent (Circle.exp s) : EuclideanSpace ℝ (Fin 1)) =
      (1 : ℝ) • Manifold.circleExpVelocity s := by
  have hfun : (fun t : ℝ => Circle.exp s * Circle.exp t) =
      fun t : ℝ => Circle.exp s * Circle.exp (1 * t) := by
    funext t
    rw [one_mul]
  unfold circleTangent
  rw [hfun]
  exact Manifold.mfderiv_circleExp_mul_circleExp s 1

/-- The vector `circleTangent x` is not zero. -/
theorem circleTangent_ne_zero (x : Circle) : circleTangent x ≠ 0 :=
  Manifold.circle_vectorField_ne_zero one_ne_zero circleTangent_exp x

/-- The vectors `circleTangent x` form a continuous vector field on the circle. -/
theorem continuous_circleTangent :
    Continuous fun x : Circle => (⟨x, circleTangent x⟩ : TangentBundle (𝓡 1) Circle) :=
  Manifold.continuous_circle_vectorField circleTangent_exp

/-- The vector `circleTangent x`, as a basis of the tangent line of the circle at `x`. -/
def circleFrame (x : Circle) : Basis (Fin 1) ℝ (TangentSpace (𝓡 1) x) :=
  FiniteDimensional.basisSingleton (Fin 1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1))
    (circleTangent x) (circleTangent_ne_zero x)

theorem circleFrame_apply (x : Circle) (i : Fin 1) : circleFrame x i = circleTangent x :=
  FiniteDimensional.basisSingleton_apply (Fin 1) _ _ _ i

/-- The standard orientation of the unit circle of `ℂ`: the counterclockwise one.  At every point
`x` the positive tangent vectors are the positive multiples of the velocity of the curve
`t ↦ x * exp (i t)`.

See more: cdm-vassiliev-book p.17
See more: cdm-vassiliev-book p.18
Convention: the circle is Mathlib's `Circle`, the unit circle of `ℂ`, with the plane `ℝ²` of the source read as `ℂ`; counterclockwise is the direction in which the argument increases, so `t ↦ exp (i t) = (cos t, sin t)` preserves orientation. -/
def circleOrientation : Manifold.Orientation (𝓡 1) Circle where
  toFun x := ((circleFrame x).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).orientation
  locally_const := Manifold.Orientation.eventually_map_frame_orientation
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) circleFrame fun i => by
      simp only [circleFrame_apply]
      exact continuous_circleTangent

/-- The standard orientation of the torus `Circle × Circle`: the product of the counterclockwise
orientations of the two circles, first factor first.  At a point `(a, b)` the velocity of
`t ↦ (a * exp (i t), b)` followed by the velocity of `t ↦ (a, b * exp (i t))` is a positive
basis of the tangent plane.

See more: standard textbooks
Convention: first factor first; exchanging the two factors reverses this orientation. -/
def torusOrientation : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle) :=
  circleOrientation.prod circleOrientation

end Surface
