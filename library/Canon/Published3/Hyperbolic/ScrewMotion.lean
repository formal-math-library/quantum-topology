import Canon.Hyperbolic.ComplexLength
import Canon.Lemmas.Hyperbolic.AffineMatrix
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Screw motions of hyperbolic 3-space

The orientation-preserving isometries of hyperbolic 3-space that keep a geodesic and its direction
translate along this geodesic and turn about it. They form a group with one complex parameter, whose
real part is the distance and whose imaginary part is the angle.

## Main definition

* `Published3.Hyperbolic.screwMotion h`: the homomorphism from the additive group `ℂ` to the
  isometry group of hyperbolic 3-space whose values are the screw motions along the geodesic that
  the isometry `h` makes of the vertical geodesic from `0` to `∞`.
-/

noncomputable section

namespace Published3.Hyperbolic

open _root_.Hyperbolic

/-- The isometry of hyperbolic 3-space that translates by the distance `re u` along the vertical
geodesic from `0` to `∞` and turns by the angle `im u` about it: the point `(z, t)` is sent to
`(exp u * z, exp (re u) * t)`. -/
def verticalScrewMotion (u : ℂ) : UpperHalfSpace ≃ᵢ UpperHalfSpace where
  toFun := UpperHalfSpace.axial u
  invFun := UpperHalfSpace.axial (-u)
  left_inv p := UpperHalfSpace.ext
    (by simp [UpperHalfSpace.axial, ← mul_assoc, ← Complex.exp_add])
    (by simp [UpperHalfSpace.axial, ← mul_assoc, ← Real.exp_add])
  right_inv p := UpperHalfSpace.ext
    (by simp [UpperHalfSpace.axial, ← mul_assoc, ← Complex.exp_add])
    (by simp [UpperHalfSpace.axial, ← mul_assoc, ← Real.exp_add])
  isometry_toFun := by
    have h : UpperHalfSpace.axial u = fun p => affineMatrix u 0 • p := funext fun p =>
      UpperHalfSpace.ext (by rw [affineMatrix_smul_z, add_zero]; rfl)
        (by rw [affineMatrix_smul_t]; rfl)
    rw [h]
    exact isometry_smul _ _

/-- The screw motion with parameter zero is the identity. -/
theorem verticalScrewMotion_zero : verticalScrewMotion 0 = 1 :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext
    (by simp [verticalScrewMotion, UpperHalfSpace.axial])
    (by simp [verticalScrewMotion, UpperHalfSpace.axial])

/-- Composing two screw motions along the vertical geodesic adds their parameters. -/
theorem verticalScrewMotion_add (u v : ℂ) :
    verticalScrewMotion (u + v) = verticalScrewMotion u * verticalScrewMotion v :=
  IsometryEquiv.ext fun p => UpperHalfSpace.ext
    (by simp [verticalScrewMotion, UpperHalfSpace.axial, IsometryEquiv.mul_apply,
      Complex.exp_add, mul_assoc])
    (by simp [verticalScrewMotion, UpperHalfSpace.axial, IsometryEquiv.mul_apply,
      Real.exp_add, mul_assoc])

/-- The group of screw motions along a geodesic of hyperbolic 3-space, with one complex parameter
`u`. The geodesic is the image under the isometry `h` of the vertical geodesic from `0` to `∞`,
directed from the image of `0` to that of `∞`. The isometry with parameter `u` translates along it
by the signed distance `re u` and turns about it by the angle `im u`: it sends the point `h (z, t)`
to `h (exp u * z, exp (re u) * t)`. Composing two screw motions adds their parameters.

See more: thurston-gt3m-notes p.242 ; purcell-hyperbolic-knot-theory p.122 ; purcell-hyperbolic-knot-theory p.50
Convention: the parameter is the complex length `distance + i angle`, which is twice the exponent `w` in the matrices of p.242; the angle is a real number, so the homomorphism is not injective; if `h` reverses orientation the angle is counted in the other sense about the directed geodesic. -/
def screwMotion (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    Multiplicative ℂ →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) where
  toFun u := h * verticalScrewMotion u.toAdd * h⁻¹
  map_one' := by simp [verticalScrewMotion_zero]
  map_mul' u v := by simp [verticalScrewMotion_add, mul_assoc]

end Published3.Hyperbolic
