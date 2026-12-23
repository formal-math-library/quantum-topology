/-
Twists of the plane about a point.
-/
import Mathlib.Geometry.Euclidean.Angle.Oriented.Rotation

/-!
# Twists of the plane about a point

Let `V` be an oriented Euclidean plane and `c` a point of it.  A map that turns each circle about
`c` by an angle depending on its radius alone is a twist of the plane about `c`.  The model is the
twist map of a round annulus, `(θ, r) ↦ (θ + φ r, r)` in polar coordinates.

* If `φ` vanishes from some radius on and is a whole number of turns near the centre, or the other
  way round, the twist is a power of the Dehn twist about a circle with centre `c`.
* If `φ` vanishes from some radius on and is half a turn near the centre, it is a half twist,
  which exchanges opposite points of a disc about `c`.
* The twists with the angle functions `t • φ`, for `t` from `0` to `1`, join the identity to the
  twist with the angle function `φ`.

## Main definitions

* `Published2.PlaneTwist.twist o c φ`: the twist of the plane about the point `c` with the
  angle function `φ`.
-/

noncomputable section

namespace Published2.PlaneTwist

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (Module.finrank ℝ V = 2)]

/-- The **twist of the plane** about the point `c` with the angle function `φ`: the homeomorphism
of the oriented Euclidean plane `V` which turns every point `x` about `c` by the angle `φ r`,
where `r` is the distance of `x` from `c`.  So it maps each circle with centre `c` to itself, and
its inverse is the twist with the angle function `-φ`.

Angles are in radians and positive in the direction of the orientation `o`, which is
counterclockwise for the standard orientation of the complex plane.  The function `φ` is any
continuous real function; its values at negative numbers play no role.

Original citation: Farb, Margalit, A Primer on Mapping Class Groups.
See more: standard notion (Martelli, An Introduction to Geometric Topology, arXiv:1610.02592, Section 6.5.3,
the twist map of an annulus in polar coordinates; Wajnryb, An elementary approach to the mapping
class group of a surface, arXiv:math/9912248, Definition 1; Canary and McCullough, Homotopy
Equivalences of 3-Manifolds and Deformation Theory of Kleinian Groups)
Convention: the angle is any continuous function of the radius, on the whole plane; the Dehn twists of round annuli are the cases where it is constant outside an interval of radii, with two values that differ by one turn and one of them zero. -/
def twist (o : Orientation ℝ V (Fin 2)) (c : V) (φ : C(ℝ, ℝ)) : V ≃ₜ V where
  toFun x := c + o.rotation (φ ‖x - c‖ : ℝ) (x - c)
  invFun x := c + o.rotation (-φ ‖x - c‖ : ℝ) (x - c)
  left_inv x := by
    beta_reduce
    rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map, Orientation.rotation_rotation,
      ← Real.Angle.coe_add, neg_add_cancel, Real.Angle.coe_zero, Orientation.rotation_zero]
    exact add_sub_cancel c x
  right_inv x := by
    beta_reduce
    rw [add_sub_cancel_left, LinearIsometryEquiv.norm_map, Orientation.rotation_rotation,
      ← Real.Angle.coe_add, add_neg_cancel, Real.Angle.coe_zero, Orientation.rotation_zero]
    exact add_sub_cancel c x
  continuous_toFun := by
    simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    fun_prop
  continuous_invFun := by
    simp only [Orientation.rotation_apply, Real.Angle.cos_coe, Real.Angle.sin_coe]
    fun_prop

end Published2.PlaneTwist
