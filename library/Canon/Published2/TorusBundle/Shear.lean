/-
Twists of the torus along a factor.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Shears of the torus

A shear turns the circles of the torus that are parallel to the first factor, each one by an angle
that depends on its height. Dehn twists along the first factor are of this form.

## Main definitions

* `Published2.TorusBundle.shear τ`: the shear `(x, y) ↦ (x τ(y), y)`.
-/

namespace Published2.TorusBundle

/-- The **shear** of the torus `S¹ × S¹` along its first factor with the profile `τ : S¹ → S¹`: the
homeomorphism `(x, y) ↦ (x τ(y), y)`. It is the `e`-fold Dehn twist along the first factor, up to
isotopy, if the profile has the degree `e`.

See more: standard textbooks -/
noncomputable def shear (τ : C(Circle, Circle)) : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1 * τ p.2, p.2)
  invFun p := (p.1 * (τ p.2)⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp

end Published2.TorusBundle
