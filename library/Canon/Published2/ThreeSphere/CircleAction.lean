import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Circle actions on the three-sphere

The three-sphere is the unit sphere of `ℂ²`.  For integers `m` and `n` the circle acts on it by
turning the first complex coordinate `m` times and the second one `n` times.

## Main definitions

* `Published2.ThreeSphere.circleAction m n`: the action `(z₁, z₂) ↦ (ζ ^ m z₁, ζ ^ n z₂)` of the
  circle on the three-sphere.
-/

open Metric

namespace Published2.ThreeSphere

/-- The map `(z₁, z₂) ↦ (a z₁, b z₂)` of the unit sphere of `ℂ²` for unit complex numbers `a` and
`b`. -/
private noncomputable def turn (a b : Circle) (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 :=
  ⟨!₂[a * z.1 0, b * z.1 1], by
    have h := mem_sphere_zero_iff_norm.1 z.2
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    simpa [EuclideanSpace.norm_eq, Circle.norm_coe] using h⟩

private theorem turn_turn (a b c d : Circle) (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) :
    turn a b (turn c d z) = turn (a * c) (b * d) z :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [turn, mul_assoc])

private theorem turn_one (z : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) : turn 1 1 z = z :=
  Subtype.ext (PiLp.ext fun i => by fin_cases i <;> simp [turn])

private theorem continuous_turn (a b : Circle) : Continuous (turn a b) := by
  refine Continuous.subtype_mk ?_ _
  fun_prop

/-- The circle action on the three-sphere with weights `m` and `n`: the unit complex number `ζ`
sends the point `(z₁, z₂)` of the unit sphere of `ℂ²` to `(ζ ^ m z₁, ζ ^ n z₂)`.  It is given as
a homomorphism from the circle to the group of homeomorphisms of the sphere.

For coprime positive `m` and `n` the torus knot `z₁ ^ n = z₂ ^ m` is an invariant set, and the
orbits are the fibres of a Seifert fibration of the sphere; for `m = n = 1` they are the fibres
of the Hopf fibration.

See more: aganagic-shakirov-knot-homology-refined p.32
See more: aganagic-shakirov-knot-homology-refined p.24
Convention: the weights are any integers, the source's being the positive coprime pair of a torus knot; the first weight turns the first coordinate. -/
noncomputable def circleAction (m n : ℤ) :
    Circle →* (sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℂ (Fin 2)) 1) where
  toFun ζ :=
    { toFun := turn (ζ ^ m) (ζ ^ n)
      invFun := turn (ζ ^ m)⁻¹ (ζ ^ n)⁻¹
      left_inv z := by rw [turn_turn, inv_mul_cancel, inv_mul_cancel, turn_one]
      right_inv z := by rw [turn_turn, mul_inv_cancel, mul_inv_cancel, turn_one]
      continuous_toFun := continuous_turn _ _
      continuous_invFun := continuous_turn _ _ }
  map_one' := by
    ext1 z
    change turn _ _ z = z
    rw [one_zpow, one_zpow, turn_one]
  map_mul' ζ η := by
    ext1 z
    change turn _ _ z = turn _ _ (turn _ _ z)
    rw [turn_turn, mul_zpow, mul_zpow]

end Published2.ThreeSphere
