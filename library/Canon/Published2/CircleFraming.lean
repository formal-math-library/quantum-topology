import Canon.Lemmas.Links2.CircleFraming.Rotation

/-!
# The tangent framing of the circle

The circle is a Lie group, so its tangent bundle has a framing that is invariant under rotations.

## Main definition

* `Published2.circleFraming`: the loop of the positive unit tangent vectors of the circle.
-/

open Metric
open scoped Manifold

namespace Published2

/-- The *tangent framing* of the circle, which is also its Lie group framing: the loop in the bundle
of the positively oriented frames that sends each point of the unit circle to the velocity there
when the circle turns counterclockwise with unit speed.

See more: schommer-pries-tori-detect-invertibility p.18
Convention: the circle is the unit circle of the plane with its counterclockwise orientation. -/
noncomputable def circleFraming :
    C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Manifold.OrientedFrameBundle (Manifold.sphereOrientation 1)) where
  toFun x := ⟨(x, fun _ => CircleRotation.velocity 1 x),
    CircleRotation.isOrientedFrame_velocity (by norm_num) x⟩
  continuous_toFun := by
    exact (continuous_id.prodMk
      (continuous_pi fun _ => CircleRotation.continuous_velocity _)).subtype_mk _

end Published2
