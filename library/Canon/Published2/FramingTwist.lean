/-
Twists of a trivialisation of an oriented plane bundle over a circle.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Twists of a trivialisation over a circle

The normal bundle of an oriented knot is an oriented plane bundle over a circle, so it is trivial,
and a tubular neighbourhood of the knot is an open solid torus `S¹ × ℂ`.  Two trivialisations
differ by a map of the circle to the group of rotations of the plane.

## Main definitions

* `Published2.FramingTwist.twist g`: the twist of `S¹ × ℂ` by the map `g` of the circle to `SO(2)`.
-/

namespace Published2.FramingTwist

/-- The **twist** of the trivial plane bundle `S¹ × ℂ` over the circle by a map `g` of the circle
to the group `SO(2)` of rotations of the plane: the homeomorphism `(w, z) ↦ (w, g(w) z)`, which
turns the plane over the point `w` about its centre by the phase `g(w)`.  While `w` runs once
around the circle, the planes make as many full turns as the degree of `g` says.

See more: witten-fivebranes-knots p.57; klug-arf-proper-link p.4
Convention: `SO(2)` is the unit circle of `ℂ`, which acts on `ℂ` by multiplication; a trivialisation of the normal bundle of a knot identifies it with `S¹ × ℂ`, the circle first. -/
noncomputable def twist (g : C(Circle, Circle)) : Circle × ℂ ≃ₜ Circle × ℂ where
  toFun p := (p.1, g p.1 * p.2)
  invFun p := (p.1, (g p.1)⁻¹ * p.2)
  left_inv p := Prod.ext rfl (inv_mul_cancel_left₀ (Circle.coe_ne_zero _) _)
  right_inv p := Prod.ext rfl (mul_inv_cancel_left₀ (Circle.coe_ne_zero _) _)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop (disch := simp)

end Published2.FramingTwist
